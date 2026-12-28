import SixBirdsBH.Replica.Gravitational.WallLatentCenter
import SixBirdsBH.Replica.Gravitational.WallArcWard
import SixBirdsBH.Replica.Gravitational.WallArcExpansion
import SixBirdsBH.Replica.Gravitational.WallArcIdentity
import SixBirdsBH.Replica.Gravitational.WallDriftTrace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# M4B.3 Actual Clipped Scalar-Mode Covariance, Exact Whitening, and Growing-Head Operator Decorrelation

Establishes the complete scalar-mode whitening layer required by M4B.3 §6 and M4B.4:
1. **Observable-Weighted Finite Ward Identity (`Field.ward_weighted`, `ward_traceGap_identity`):**
   differentiates `g(x + t v(x)) * shifted V v t x` on `bohrOrderedSpectrum` to obtain the exact
   finite-`D` covariance identity for `traceGap hl X k` against `D * delta hl X (xi V (lift f_m))`.
2. **Exact Chebyshev Orthogonality (`arcs_traceMode_eq`, `integral_deriv_traceMode_mul_lift`):**
   proves `arcs lam (bohrWardTraceMode lam m) x = a⁻¹ U_m(x / a)` and
   `∫ deriv (bohrWardTraceMode lam k) * lift lam (bohrWardTraceMode lam m) dμ_q = ((k+1)/4) δ_{k,m}`.
3. **Explicit `m`-Growth Envelopes & Quadratic Edge Vanishing (`lift_deriv_growth`, `abs_defect_le_sq`):**
   uniform `C * (m+1)^3 * R_w^m` bounds on derivatives of `bohrWardTraceMode`, `lift`, `chord`, and
   `defect` on `[-wall lam, wall lam]`, plus `|defect_m x| ≤ C_m (max 0 (|x| - a))²`.
4. **Parametric `δ`-Rigidity, No-Op Clipping on Good Event, Actual Clipped-Mode Covariance Convergence,
   and Exact Whitening (`clippedModeCov_tendsto_diag`, `whiteningMat_isInverseSqrt`, `whitenedAug_orthonormal`):**
   proves for any growing head `h_i = o(log D_i)` that the ACTUAL finite-`D` clipped-mode covariance
   matrix `Σ_D = E[U Uᵀ]` converges in operator norm to `diag((k+1)/4)`, satisfies `λ_min(Σ_D) ≥ 1/8`
   eventually, and defines the exact symmetric inverse square root `Σ_D^{-1/2}`, whitened modes
   `Y = Σ_D^{-1/2} U`, and augmented vector `Z = (1, Y)` satisfying `E[Z_a Z_b] = δ_{ab}` exactly.
5. **Deterministic `D^{1/8 + o(1)}` Bound, Subpower Fixed Moments, and Growing-Head Operator Decorrelation
   (`whitenedAug_sup_bound`, `whitenedAug_moment_subpower`, `whitenedAug_operator_decorrelation`):**
   proves `‖Z(X)‖₂ ≤ D^{1/8 + o(1)}` deterministically on every `X`, `D^{-ε} E[‖Z‖₂^p] → 0` for every
   fixed `p : ℕ` and `ε > 0`, and `E[Z_a Z_b G_D(X)] = δ_{ab} E[G_D(X)] + o(1)` in full `(h+1)×(h+1)`
   block-operator norm for any bounded raw-coordinate-sensitive map `G_D`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real Polynomial Polynomial.Chebyshev
open scoped ENNReal Topology Interval BigOperators
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles BohrBeyRigidity

set_option maxHeartbeats 1200000

/-! ### Section 1: Observable-Weighted Finite Ward Identity -/

section WeightedWard

/-- Change-of-variables invariance with a smooth observable `g(move v t x)` on `bohrOrderedSpectrum`. -/
theorem field_constant_mass_weighted {l r t : ℝ} {v : ℝ → ℝ} (h : Field l r v)
    (hp : Positive l r v t) (D : ℕ) (V : ℝ → ℝ) (g : (Fin D → ℝ) → ℝ) :
    (∫ x in bohrOrderedSpectrum D l r, g (move v t x) * shifted V v t x) =
      ∫ x in bohrOrderedSpectrum D l r, g x * bohrRawDensityWeight V x := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    (bohrOrderedSpectrum_measurable D l r)
    (fun x _ => (derivative h.regular t x).hasFDerivWithinAt)
    (h.injection hp) (fun y => g y * bohrRawDensityWeight V y)
  rw [h.domain hp] at he
  rw [he]
  refine setIntegral_congr_fun (bohrOrderedSpectrum_measurable _ _ _) fun x hx => ?_
  rw [smul_eq_mul, bohrRawDensityWeight]
  have hsq := h.full_square hp x hx
  unfold shifted move
  calc g (fun i => walk v t (x i)) *
          (factors v t x * Real.exp (-(D : ℝ) * ∑ i, V (walk v t (x i))) * bohrRawVandermonde x)
      = g (fun i => walk v t (x i)) *
          (Real.exp (-(D : ℝ) * ∑ i, V (walk v t (x i))) *
            (factors v t x * bohrRawVandermonde x)) := by ring
    _ = g (fun i => walk v t (x i)) *
          (Real.exp (-(D : ℝ) * ∑ i, V (walk v t (x i))) *
            (|(jacobian v t x).det| * bohrRawVandermonde (move v t x))) := by rw [← hsq]
    _ = |(jacobian v t x).det| * (g (fun i => walk v t (x i)) *
          (Real.exp (-(D : ℝ) * ∑ i, V (walk v t (x i))) * bohrRawVandermonde (fun i => walk v t (x i)))) := by
        unfold move; ring

/-- Derivative of `t ↦ g (move v t x) * shifted V v t x` at `t`. -/
def changeWeightObs {D : ℕ} (V v : ℝ → ℝ) (g : (Fin D → ℝ) → ℝ) (t : ℝ) (x : Fin D → ℝ) : ℝ :=
  fderiv ℝ g (move v t x) (fun i => v (x i)) * shifted V v t x +
    g (move v t x) * changeWeight V v t x

theorem hasDerivAt_move {D : ℕ} (v : ℝ → ℝ) (x : Fin D → ℝ) (t : ℝ) :
    HasDerivAt (fun s => move v s x) (fun i => v (x i)) t := by
  rw [hasDerivAt_pi]
  intro i
  simpa [move, walk] using (((hasDerivAt_id' t).mul_const (v (x i))).const_add (x i))

theorem hasDerivAt_shiftedObs {D : ℕ} {V v : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    {g : (Fin D → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (x : Fin D → ℝ) (t : ℝ) :
    HasDerivAt (fun s => g (move v s x) * shifted V v s x) (changeWeightObs V v g t x) t := by
  have hg_d : HasDerivAt (fun s => g (move v s x)) (fderiv ℝ g (move v t x) (fun i => v (x i))) t :=
    ((hg.differentiable one_ne_zero (move v t x)).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_move v x t)
  exact hg_d.mul (measure_diff hV v x t)

theorem changeWeightObs_cont {D : ℕ} {V v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hV : ContDiff ℝ 1 V)
    {g : (Fin D → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (Function.uncurry (changeWeightObs V v g)) := by
  have hmove : Continuous (fun p : ℝ × (Fin D → ℝ) => move v p.1 p.2) := by
    refine continuous_pi fun i => ?_
    unfold move walk
    exact (continuous_apply i |>.comp continuous_snd).add
      (continuous_fst.mul (hv.continuous.comp (continuous_apply i |>.comp continuous_snd)))
  have hvec : Continuous (fun p : ℝ × (Fin D → ℝ) => (fun i : Fin D => v (p.2 i))) :=
    continuous_pi fun i => hv.continuous.comp (continuous_apply i |>.comp continuous_snd)
  have hfderiv_c : Continuous (fun p : ℝ × (Fin D → ℝ) => fderiv ℝ g (move v p.1 p.2) (fun i => v (p.2 i))) :=
    ((hg.continuous_fderiv one_ne_zero).comp hmove).clm_apply hvec
  have hshifted_c : Continuous (fun p : ℝ × (Fin D → ℝ) => shifted V v p.1 p.2) := by
    have hc := hv.continuous
    have he := hV.continuous
    unfold shifted factors WallInverse.factor walk bohrRawVandermonde
    fun_prop
  unfold Function.uncurry changeWeightObs
  exact (hfderiv_c.mul hshifted_c).add ((hg.continuous.comp hmove).mul (change_cont hv hV))

/-- **Observable-Weighted Finite `β = 2` Ward Identity:**
for any `Field l r v`, `ContDiff ℝ 1 V`, and `ContDiff ℝ 1 g`:
`∫ (g x * score V v x + Dg(x)[v(x)]) ∂bohrRawSpectrumLaw D V l r = 0`. -/
theorem field_ward_weighted {l r : ℝ} {v V : ℝ → ℝ} (h : Field l r v) (D : ℕ)
    (hV : ContDiff ℝ 1 V) {g : (Fin D → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ x, (g x * score V v x + fderiv ℝ g x (fun i => v (x i)))
      ∂bohrRawSpectrumLaw D V l r = 0 := by
  have hunnorm : (∫ x in bohrOrderedSpectrum D l r,
      bohrRawDensityWeight V x * (g x * score V v x + fderiv ℝ g x (fun i => v (x i)))) = 0 := by
    let μ : Measure (Fin D → ℝ) := volume.restrict (bohrOrderedSpectrum D l r)
    haveI : IsFiniteMeasure μ := finite_box D l r
    have hm : ∀ᵐ x ∂μ, x ∈ box D l r :=
      (ae_restrict_mem (bohrOrderedSpectrum_measurable D l r)).mono fun _ hx => hx.2
    have hF_cont : ∀ t, Continuous (fun x : Fin D → ℝ => g (move v t x) * shifted V v t x) := fun t => by
      have hm_t : Continuous (move (D := D) v t) := continuous_pi fun i => by
        unfold move walk; exact (continuous_apply i).add (continuous_const.mul (h.regular.continuous.comp (continuous_apply i)))
      exact (hg.continuous.comp hm_t).mul (shifted_cont h.regular hV.continuous t)
    have hdiff := integral_derivative (μ := μ)
      (F := fun t x => g (move v t x) * shifted V v t x)
      (G := changeWeightObs V v g)
      (box_compact D l r) hm hF_cont
      (box_int (l := l) (r := r) (hF_cont 0))
      (changeWeightObs_cont h.regular hV hg)
      (hasDerivAt_shiftedObs hV hg)
    have hconst : (fun t => ∫ x in bohrOrderedSpectrum D l r, g (move v t x) * shifted V v t x) =ᶠ[𝓝 0]
        fun _ => ∫ x in bohrOrderedSpectrum D l r, g x * bohrRawDensityWeight V x :=
      h.small.mono fun _ hp => field_constant_mass_weighted h hp D V g
    have hzero : (∫ x in bohrOrderedSpectrum D l r, changeWeightObs V v g 0 x) = 0 :=
      (hdiff.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const (0 : ℝ) _)
    have hpt : ∀ x, changeWeightObs V v g 0 x =
        bohrRawDensityWeight V x * (g x * score V v x + fderiv ℝ g x (fun i => v (x i))) := fun x => by
      unfold changeWeightObs
      have hm0 : move v 0 x = x := by ext i; simp [move, walk]
      have hs0 : shifted V v 0 x = bohrRawDensityWeight V x := by
        unfold shifted factors WallInverse.factor walk bohrRawDensityWeight
        simp
      rw [hm0, hs0, score_eq]
      ring
    simp_rw [hpt] at hzero
    exact hzero
  rw [bohrRawSpectrumLaw, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x : Fin D → ℝ => ENNReal.ofReal (bohrRawDensityWeight V x))
      (raw_cont hV.continuous).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hn (x : Fin D → ℝ) : 0 ≤ bohrRawDensityWeight V x :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, hunnorm, mul_zero]

/-- Fréchet derivative of `traceGap hl X k` along a coordinatewise vector `w`. -/
theorem fderiv_traceGap {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 0 < D) (k : ℕ)
    (X w : Fin D → ℝ) :
    fderiv ℝ (fun Y : Fin D → ℝ => traceGap hl Y k) X w =
      ∑ i : Fin D, deriv (bohrWardTraceMode lam k) (X i) * w i := by
  have hDne : (D : ℝ) ≠ 0 := by positivity
  have heq : (fun Y : Fin D → ℝ => traceGap hl Y k) =
      fun Y => (∑ i : Fin D, bohrWardTraceMode lam k (Y i)) -
        (D : ℝ) * ∫ x, bohrWardTraceMode lam k x ∂(qLaw hl : Measure ℝ) := by
    funext Y
    unfold traceGap delta sample
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hDne, one_mul]
  rw [heq]
  have hf : ∀ i : Fin D, HasFDerivAt (fun Y : Fin D → ℝ => bohrWardTraceMode lam k (Y i))
      ((deriv (bohrWardTraceMode lam k) (X i)) • ContinuousLinearMap.proj i) X := fun i => by
    have hd := ((trace_smooth k lam).differentiable one_ne_zero (X i)).hasDerivAt
    exact HasDerivAt.comp_hasFDerivAt X hd (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hf i
  have hsub := hsum.fun_sub (hasFDerivAt_const ((D : ℝ) * ∫ x, bohrWardTraceMode lam k x ∂(qLaw hl : Measure ℝ)) X)
  rw [hsub.fderiv]
  simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

theorem contDiff_traceGap {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    ContDiff ℝ 1 (fun Y : Fin D → ℝ => traceGap hl Y k) := by
  have hDne : (D : ℝ) ≠ 0 := by positivity
  have heq : (fun Y : Fin D → ℝ => traceGap hl Y k) =
      fun Y => (∑ i : Fin D, bohrWardTraceMode lam k (Y i)) -
        (D : ℝ) * ∫ x, bohrWardTraceMode lam k x ∂(qLaw hl : Measure ℝ) := by
    funext Y; unfold traceGap delta sample
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hDne, one_mul]
  rw [heq]
  exact (ContDiff.sum fun i _ => (trace_smooth k lam).comp (contDiff_apply ℝ ℝ i)).sub contDiff_const

/-- **Exact Finite-`D` Trace-Gap Covariance Ward Identity:**
`E[traceGap_k * (D * delta (xi V v))] = E[sample (f_k' * v)] + E[traceGap_k * (D * second (chord v))]`. -/
theorem ward_traceGap_identity (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam) {D : ℕ}
    (hD : 2 ≤ D) (k : ℕ) {v : ℝ → ℝ} (hvF : Field (-wall lam) (wall lam) v) (hv3 : ContDiff ℝ 3 v) :
    (∫ X, traceGap hl X k * ((D : ℝ) * delta hl X (xi hl (potential lam) v)) ∂law lam D) =
      (∫ X, sample X (fun x => deriv (bohrWardTraceMode lam k) x * v x) ∂law lam D) +
      ∫ X, traceGap hl X k * ((D : ℝ) * second hl X (chord v)) ∂law lam D := by
  haveI := probability hl hD
  have hDpos : 0 < D := by omega
  have hDne : (D : ℝ) ≠ 0 := by positivity
  have hV1 : ContDiff ℝ 1 (potential lam) := (regular hl).of_le (by norm_num)
  have hV2 : ContDiff ℝ 2 (potential lam) := (regular hl).of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv3.of_le (by norm_num)
  have hw := field_ward_weighted hvF D hV1 (contDiff_traceGap hl hDpos k)
  change (∫ X, (traceGap hl X k * score (potential lam) v X +
      fderiv ℝ (fun Y => traceGap hl Y k) X (fun i => v (X i))) ∂law lam D) = 0 at hw
  have hbase0 : base hl (potential lam) v = 0 := zero_base hl bey hvF hv3
  have hpt : ∀ X : Fin D → ℝ,
      (traceGap hl X k * score (potential lam) v X +
        fderiv ℝ (fun Y => traceGap hl Y k) X (fun i => v (X i))) / (D : ℝ) =
      (sample X (fun x => deriv (bohrWardTraceMode lam k) x * v x) +
        traceGap hl X k * ((D : ℝ) * second hl X (chord v))) -
      traceGap hl X k * ((D : ℝ) * delta hl X (xi hl (potential lam) v)) := fun X => by
    have hexp := expansion hl hDpos hvF.regular hV1 X
    rw [hbase0, sub_zero] at hexp
    have hscore : score (potential lam) v X =
        (D : ℝ) ^ 2 * (second hl X (chord v) - delta hl X (xi hl (potential lam) v)) := by
      have := congrArg (· * (D : ℝ) ^ 2) hexp
      dsimp only at this
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hDne)] at this
      linarith
    rw [hscore, fderiv_traceGap hl hDpos k X (fun i => v (X i))]
    unfold sample
    field_simp [hDne]
    ring
  have hdiv : (∫ X, (traceGap hl X k * score (potential lam) v X +
      fderiv ℝ (fun Y => traceGap hl Y k) X (fun i => v (X i))) / (D : ℝ) ∂law lam D) = 0 := by
    rw [integral_div, hw, zero_div]
  simp_rw [hpt] at hdiv
  have hi_s : Integrable (fun X : Fin D → ℝ =>
      sample X (fun x => deriv (bohrWardTraceMode lam k) x * v x)) (law lam D) :=
    wall_int hl hD (sample_cont D (((trace_smooth k lam).continuous_deriv le_rfl).mul hvF.regular.continuous))
  have hi_sec : Integrable (fun X : Fin D → ℝ =>
      traceGap hl X k * ((D : ℝ) * second hl X (chord v))) (law lam D) :=
    wall_int hl hD ((gap_cont hl k D).mul (continuous_const.mul (second_cont hl D hvF.regular)))
  have hi_xi : Integrable (fun X : Fin D → ℝ =>
      traceGap hl X k * ((D : ℝ) * delta hl X (xi hl (potential lam) v))) (law lam D) :=
    wall_int hl hD ((gap_cont hl k D).mul (continuous_const.mul (error_cont hl D (xi_smooth hl hV2 hv2).continuous)))
  have hdiv_sub := integral_sub (hi_s.add hi_sec) hi_xi
  have hdiv_add := integral_add hi_s hi_sec
  change (∫ X, ((sample X (fun x => deriv (bohrWardTraceMode lam k) x * v x) +
      traceGap hl X k * ((D : ℝ) * second hl X (chord v))) -
      traceGap hl X k * ((D : ℝ) * delta hl X (xi hl (potential lam) v))) ∂law lam D) = 0 at hdiv
  change (∫ X, ((sample X (fun x => deriv (bohrWardTraceMode lam k) x * v x) +
      traceGap hl X k * ((D : ℝ) * second hl X (chord v))) -
      traceGap hl X k * ((D : ℝ) * delta hl X (xi hl (potential lam) v))) ∂law lam D) =
    (∫ X, (sample X (fun x => deriv (bohrWardTraceMode lam k) x * v x) +
      traceGap hl X k * ((D : ℝ) * second hl X (chord v))) ∂law lam D) -
    (∫ X, traceGap hl X k * ((D : ℝ) * delta hl X (xi hl (potential lam) v)) ∂law lam D) at hdiv_sub
  change (∫ X, (sample X (fun x => deriv (bohrWardTraceMode lam k) x * v x) +
      traceGap hl X k * ((D : ℝ) * second hl X (chord v))) ∂law lam D) =
    (∫ X, sample X (fun x => deriv (bohrWardTraceMode lam k) x * v x) ∂law lam D) +
    (∫ X, traceGap hl X k * ((D : ℝ) * second hl X (chord v)) ∂law lam D) at hdiv_add
  linarith

end WeightedWard

/-! ### Section 2: Exact Chebyshev Orthogonality on `arc a` -/

section ChebyshevOrthog

theorem integral_cos_nat_mul_Ioc (n : ℕ) :
    (∫ θ in (0 : ℝ)..π, Real.cos ((n : ℝ) * θ)) = if n = 0 then π else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hd : ∀ θ : ℝ, HasDerivAt (fun t => Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * θ)) θ := fun θ => by
      have h1 : HasDerivAt (fun t => (n : ℝ) * t) (n : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
      have h2 := (Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ h1
      simpa [mul_div_cancel_right₀ _ hnR] using h2.div_const (n : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hpi : Real.sin ((n : ℝ) * π) = 0 := by
      simpa [mul_comm] using Real.sin_nat_mul_pi n
    simp [hpi]

theorem arc_chebT_integral {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    (∫ x, (T ℝ (n : ℤ)).eval (x / a) ∂arc a) = if n = 0 then 1 else 0 := by
  have hc : Continuous (fun x : ℝ => (T ℝ (n : ℤ)).eval (x / a)) :=
    (Polynomial.continuous _).comp (continuous_id.div_const a)
  rw [arc_eval a hc]
  have heq : (fun θ : ℝ => (T ℝ (n : ℤ)).eval (a * Real.cos θ / a)) =
      fun θ => Real.cos ((n : ℝ) * θ) := funext fun θ => by
    rw [mul_div_cancel_left₀ _ ha]
    simpa using T_real_cos θ (n : ℤ)
  rw [heq, integral_cos_nat_mul_Ioc n]
  split_ifs
  · exact inv_mul_cancel₀ pi_ne_zero
  · simp

/-- Exact Chebyshev-II Hilbert transform identity on `arc a`:
`A a (fun x => T_{m+1}(x / a)) x = a⁻¹ * U_m(x / a)` for ALL `m : ℕ` and ALL `x : ℝ`. -/
theorem arcs_chebT_eq_chebU {a : ℝ} (ha : a ≠ 0) :
    ∀ (m : ℕ) (x : ℝ),
      A a (fun z => (T ℝ ((m : ℤ) + 1)).eval (z / a)) x =
        a⁻¹ * (U ℝ (m : ℤ)).eval (x / a) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      intro x
      have hf : (fun z : ℝ => (T ℝ ((0 : ℕ) + 1 : ℤ)).eval (z / a)) = fun z => z / a := by
        funext z; simp [T_one]
      have hch : ∀ y, chord (fun z => z / a) x y = a⁻¹ := fun y => by
        unfold chord
        have hd : ∀ t, deriv (fun z => z / a) t = a⁻¹ := fun t => by
          simpa using ((hasDerivAt_id t).div_const a).deriv
        simp [hd]
      rw [show (fun z : ℝ => (T ℝ (((0 : ℕ) : ℤ) + 1)).eval (z / a)) = fun z => z / a from hf]
      unfold A; simp [hch, U_zero]
    | 1 =>
      intro x
      have hf : (fun z : ℝ => (T ℝ (((1 : ℕ) : ℤ) + 1)).eval (z / a)) = fun z => 2 * (z / a) ^ 2 - 1 := by
        funext z
        have h2 := T_add_two ℝ 0
        norm_num [T_zero, T_one] at h2
        rw [show (((1 : ℕ) : ℤ) + 1) = 2 by norm_num, h2]
        simp; ring
      have hch : ∀ y, chord (fun z => 2 * (z / a) ^ 2 - 1) x y = (2 / a ^ 2) * (x + y) := fun y => by
        by_cases hxy : x = y
        · subst hxy; rw [chord_diag]
          have hd : HasDerivAt (fun z => 2 * (z / a) ^ 2 - 1) (2 * (2 * (x / a) ^ 1 * a⁻¹)) x := by
            have h1 := ((hasDerivAt_id x).div_const a).pow 2
            simpa [div_eq_mul_inv] using (h1.const_mul 2).sub_const 1
          rw [hd.deriv]; field_simp [ha]; ring
        · apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
          rw [chord_mul (by fun_prop : ContDiff ℝ 1 fun z => 2 * (z / a) ^ 2 - 1)]
          field_simp [ha]; ring
      rw [hf]
      unfold A
      simp_rw [hch]
      have hint1 : Integrable (fun y : ℝ => (2 / a ^ 2) * x) (arc a) := integrable_const _
      have hint2 : Integrable (fun y : ℝ => (2 / a ^ 2) * y) (arc a) := (on_arc a).int (continuous_const.mul continuous_id)
      have hsplit : (fun y => (2 / a ^ 2) * (x + y)) = fun y => (2 / a ^ 2) * x + (2 / a ^ 2) * y := by
        funext y; ring
      have hy0 : (∫ y, y ∂arc a) = 0 := by
        have h1 := arc_chebT_integral ha 1
        simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, T_one, Polynomial.eval_X] at h1
        rw [integral_div] at h1
        exact (div_eq_zero_iff.mp h1).resolve_right ha
      rw [hsplit, integral_add hint1 hint2, integral_const, probReal_univ, one_smul,
        integral_const_mul, hy0, mul_zero, add_zero]
      simp only [Nat.cast_one, U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      field_simp [ha]
    | k + 2 =>
      intro x
      let f (n : ℕ) (z : ℝ) : ℝ := (T ℝ ((n : ℤ) + 1)).eval (z / a)
      have hrec_f : ∀ z, f (k + 2) z = 2 * (z / a) * f (k + 1) z - f k z := fun z => by
        dsimp only [f]
        have h := T_add_two ℝ ((k : ℤ) + 1)
        have heq : ((k + 2 : ℕ) : ℤ) + 1 = ((k : ℤ) + 1) + 2 := by push_cast; ring
        have heq1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k : ℤ) + 1) + 1 := by push_cast; ring
        rw [heq, h, heq1]
        simp
      have hsm : ∀ n, ContDiff ℝ 1 (f n) := fun n => by
        dsimp only [f]
        have hp : ContDiff ℝ 1 (fun t : ℝ => (T ℝ ((n : ℤ) + 1)).eval t) := by
          simpa only [Polynomial.coe_aeval_eq_eval] using (T ℝ ((n : ℤ) + 1)).contDiff_aeval (𝕜 := ℝ) 1
        exact hp.comp (contDiff_id.div_const a)
      have hch_rec : ∀ y, chord (f (k + 2)) x y =
          (2 / a) * f (k + 1) y + 2 * (x / a) * chord (f (k + 1)) x y - chord (f k) x y := fun y => by
        by_cases hxy : x = y
        · subst hxy
          rw [chord_diag, chord_diag, chord_diag]
          have hd : HasDerivAt (f (k + 2))
              ((2 * a⁻¹) * f (k + 1) x + 2 * (x / a) * deriv (f (k + 1)) x - deriv (f k) x) x := by
            have hfun : f (k + 2) = fun z => 2 * (z / a) * f (k + 1) z - f k z := funext hrec_f
            rw [hfun]
            have h1 : HasDerivAt (fun z => 2 * (z / a)) (2 * a⁻¹) x := by
              simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const a).const_mul 2
            have h2 := ((hsm (k + 1)).differentiable one_ne_zero x).hasDerivAt
            have h3 := ((hsm k).differentiable one_ne_zero x).hasDerivAt
            exact (h1.mul h2).sub h3
          rw [hd.deriv]; ring
        · apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
          rw [chord_mul (hsm (k + 2)), hrec_f x, hrec_f y]
          have h1 := chord_mul (hsm (k + 1)) x y
          have h2 := chord_mul (hsm k) x y
          have hmul : (x - y) * ((2 / a) * f (k + 1) y + 2 * (x / a) * chord (f (k + 1)) x y - chord (f k) x y) =
              (2 / a) * (x - y) * f (k + 1) y + 2 * (x / a) * ((x - y) * chord (f (k + 1)) x y) -
                ((x - y) * chord (f k) x y) := by ring
          rw [hmul, h1, h2]; ring
      change (∫ y, chord (f (k + 2)) x y ∂arc a) = _
      simp_rw [hch_rec]
      have hi1 : Integrable (fun y => (2 / a) * f (k + 1) y) (arc a) :=
        (on_arc a).int (continuous_const.mul (hsm (k + 1)).continuous)
      have hi2 : Integrable (fun y => 2 * (x / a) * chord (f (k + 1)) x y) (arc a) :=
        (on_arc a).int (continuous_const.mul ((chord_cont (hsm (k + 1))).comp (continuous_const.prodMk continuous_id)))
      have hi3 : Integrable (fun y => chord (f k) x y) (arc a) :=
        (on_arc a).int ((chord_cont (hsm k)).comp (continuous_const.prodMk continuous_id))
      have hsub_i := integral_sub (hi1.add hi2) hi3
      have hadd_i := integral_add hi1 hi2
      change (∫ y, (((2 / a) * f (k + 1) y + 2 * (x / a) * chord (f (k + 1)) x y) - chord (f k) x y) ∂arc a) =
        (∫ y, ((2 / a) * f (k + 1) y + 2 * (x / a) * chord (f (k + 1)) x y) ∂arc a) -
        (∫ y, chord (f k) x y ∂arc a) at hsub_i
      change (∫ y, ((2 / a) * f (k + 1) y + 2 * (x / a) * chord (f (k + 1)) x y) ∂arc a) =
        (∫ y, (2 / a) * f (k + 1) y ∂arc a) + (∫ y, 2 * (x / a) * chord (f (k + 1)) x y ∂arc a) at hadd_i
      rw [hsub_i, hadd_i, integral_const_mul, integral_const_mul]
      have hf0 : (∫ y, f (k + 1) y ∂arc a) = 0 := by
        have h := arc_chebT_integral ha (k + 2)
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte] at h
        simpa [f, Nat.cast_add, add_assoc] using h
      rw [hf0, mul_zero, zero_add]
      change 2 * (x / a) * A a (f (k + 1)) x - A a (f k) x = _
      rw [ih (k + 1) (by omega) x, ih k (by omega) x]
      have hU := U_add_two ℝ (k : ℤ)
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring, hU]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Nat.cast_add, Nat.cast_one]
      ring

theorem arcs_traceMode_eq {lam : ℝ} (hl : 0 < lam) (m : ℕ) (x : ℝ) :
    arcs lam (bohrWardTraceMode lam m) x =
      (bohrRawRadius lam)⁻¹ * (U ℝ (m : ℤ)).eval (x / bohrRawRadius lam) :=
  arcs_chebT_eq_chebU (radius_pos hl).ne' m x

/-- **Exact Clipped/Unclipped Ward Limiting Covariance Matrix:**
`∫ deriv (bohrWardTraceMode lam k) * lift lam (bohrWardTraceMode lam m) dμ_q = ((k+1)/4) δ_{k, m}`. -/
theorem integral_deriv_traceMode_mul_lift {lam : ℝ} (hl : 0 < lam) (k m : ℕ) :
    (∫ x, deriv (bohrWardTraceMode lam k) x * lift lam (bohrWardTraceMode lam m) x ∂(qLaw hl : Measure ℝ)) =
      if k = m then ((k : ℝ) + 1) / 4 else 0 := by
  let a := bohrRawRadius lam
  have ha : 0 < a := radius_pos hl
  have hfm4 : ContDiff ℝ 4 (bohrWardTraceMode lam m) := by
    let P := T ℝ ((m : ℤ) + 1)
    have he : ContDiff ℝ 4 (fun x : ℝ => P.eval x) := by
      simpa only [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) 4
    exact he.comp (contDiff_id.div_const a)
  have hfc : Continuous (fun x => deriv (bohrWardTraceMode lam k) x * lift lam (bohrWardTraceMode lam m) x) :=
    ((trace_smooth k lam).continuous_deriv le_rfl).mul (lift_reg hl hfm4).continuous
  have hq := q_contract hl hfc
  have hae : (fun x => deriv (bohrWardTraceMode lam k) x * lift lam (bohrWardTraceMode lam m) x * coeff lam x) =ᵐ[arc a]
      fun x => ((k : ℝ) + 1) * (1 - (x / a) ^ 2) *
        (U ℝ (k : ℤ)).eval (x / a) * (U ℝ (m : ℤ)).eval (x / a) := by
    filter_upwards [arc_ae a] with x hx
    rw [abs_of_pos ha] at hx
    have hlb := lift_band hl (f := bohrWardTraceMode lam m) hx
    have hder : deriv (bohrWardTraceMode lam k) x =
        (((k : ℝ) + 1) / a) * (U ℝ (k : ℤ)).eval (x / a) := by
      have ht : HasDerivAt (fun z => (T ℝ ((k : ℤ) + 1)).eval (z / a))
          (((T ℝ ((k : ℤ) + 1)).derivative).eval (x / a) * (1 / a)) x := by
        simpa only [Function.comp_def, id_eq] using
          (((T ℝ ((k : ℤ) + 1)).hasDerivAt (x / a)).comp x ((hasDerivAt_id x).div_const a))
      unfold bohrWardTraceMode
      rw [ht.deriv, T_derivative_eq_U, Polynomial.eval_mul, Polynomial.eval_intCast, add_sub_cancel_right]
      push_cast; ring
    have harc := arcs_traceMode_eq hl m x
    calc deriv (bohrWardTraceMode lam k) x * lift lam (bohrWardTraceMode lam m) x * coeff lam x
        = deriv (bohrWardTraceMode lam k) x * (lift lam (bohrWardTraceMode lam m) x * coeff lam x) := by ring
      _ = deriv (bohrWardTraceMode lam k) x * (W a x * arcs lam (bohrWardTraceMode lam m) x) := by rw [hlb]
      _ = ((((k : ℝ) + 1) / a) * (U ℝ (k : ℤ)).eval (x / a)) *
            ((a ^ 2 - x ^ 2) * (a⁻¹ * (U ℝ (m : ℤ)).eval (x / a))) := by rw [hder, harc]; rfl
      _ = ((k : ℝ) + 1) * (1 - (x / a) ^ 2) *
            (U ℝ (k : ℤ)).eval (x / a) * (U ℝ (m : ℤ)).eval (x / a) := by field_simp [ha.ne']
  rw [integral_congr_ae hae] at hq
  have htrig_c : Continuous (fun x : ℝ => ((k : ℝ) + 1) * (1 - (x / a) ^ 2) *
      (U ℝ (k : ℤ)).eval (x / a) * (U ℝ (m : ℤ)).eval (x / a)) := by
    have h1 : Continuous (fun x : ℝ => (U ℝ (k : ℤ)).eval (x / a)) :=
      (Polynomial.continuous _).comp (continuous_id.div_const a)
    have h2 : Continuous (fun x : ℝ => (U ℝ (m : ℤ)).eval (x / a)) :=
      (Polynomial.continuous _).comp (continuous_id.div_const a)
    fun_prop
  rw [arc_eval a htrig_c] at hq
  have htrig_eq : (fun θ : ℝ => ((k : ℝ) + 1) * (1 - (a * Real.cos θ / a) ^ 2) *
        (U ℝ (k : ℤ)).eval (a * Real.cos θ / a) * (U ℝ (m : ℤ)).eval (a * Real.cos θ / a)) =
      fun θ => (((k : ℝ) + 1) / 2) *
        (Real.cos ((Int.natAbs ((k : ℤ) - (m : ℤ)) : ℝ) * θ) - Real.cos (((k + m + 2 : ℕ) : ℝ) * θ)) := by
    funext θ
    rw [mul_div_cancel_left₀ _ ha.ne']
    have hsin2 : 1 - Real.cos θ ^ 2 = Real.sin θ * Real.sin θ := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hUk := U_real_cos θ (k : ℤ)
    have hUm := U_real_cos θ (m : ℤ)
    have hprod : (1 - Real.cos θ ^ 2) * (U ℝ (k : ℤ)).eval (Real.cos θ) * (U ℝ (m : ℤ)).eval (Real.cos θ) =
        Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ) := by
      rw [hsin2]
      calc Real.sin θ * Real.sin θ * (U ℝ (k : ℤ)).eval (Real.cos θ) * (U ℝ (m : ℤ)).eval (Real.cos θ)
          = ((U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ) * ((U ℝ (m : ℤ)).eval (Real.cos θ) * Real.sin θ) := by ring
        _ = Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ) := by
            rw [hUk, hUm]; push_cast; rfl
    have hdiff : Real.cos (((k : ℝ) + 1) * θ - ((m : ℝ) + 1) * θ) =
        Real.cos ((Int.natAbs ((k : ℤ) - (m : ℤ)) : ℝ) * θ) := by
      rcases le_total k m with hkm | hmk
      · have habs : (Int.natAbs ((k : ℤ) - (m : ℤ)) : ℝ) = (m : ℝ) - (k : ℝ) := by
          have : ((k : ℤ) - (m : ℤ)) ≤ 0 := by omega
          have h1 : (Int.natAbs ((k : ℤ) - (m : ℤ)) : ℤ) = (m : ℤ) - (k : ℤ) := by omega
          exact_mod_cast h1
        rw [habs, ← Real.cos_neg]
        congr 1; ring
      · have habs : (Int.natAbs ((k : ℤ) - (m : ℤ)) : ℝ) = (k : ℝ) - (m : ℝ) := by
          have h1 : (Int.natAbs ((k : ℤ) - (m : ℤ)) : ℤ) = (k : ℤ) - (m : ℤ) := by omega
          exact_mod_cast h1
        rw [habs]; congr 1; ring
    have hsum : Real.cos (((k : ℝ) + 1) * θ + ((m : ℝ) + 1) * θ) =
        Real.cos (((k + m + 2 : ℕ) : ℝ) * θ) := by
      congr 1; push_cast; ring
    have hcs := Real.cos_sub (((k : ℝ) + 1) * θ) (((m : ℝ) + 1) * θ)
    have hca := Real.cos_add (((k : ℝ) + 1) * θ) (((m : ℝ) + 1) * θ)
    rw [hdiff] at hcs; rw [hsum] at hca
    have hsin_eq : Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ) =
        (Real.cos ((Int.natAbs ((k : ℤ) - (m : ℤ)) : ℝ) * θ) -
          Real.cos (((k + m + 2 : ℕ) : ℝ) * θ)) / 2 := by linarith
    calc ((k : ℝ) + 1) * (1 - Real.cos θ ^ 2) * (U ℝ (k : ℤ)).eval (Real.cos θ) * (U ℝ (m : ℤ)).eval (Real.cos θ)
        = ((k : ℝ) + 1) * ((1 - Real.cos θ ^ 2) * (U ℝ (k : ℤ)).eval (Real.cos θ) * (U ℝ (m : ℤ)).eval (Real.cos θ)) := by ring
      _ = ((k : ℝ) + 1) * (Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ)) := by rw [hprod]
      _ = (((k : ℝ) + 1) / 2) * (Real.cos ((Int.natAbs ((k : ℤ) - (m : ℤ)) : ℝ) * θ) -
            Real.cos (((k + m + 2 : ℕ) : ℝ) * θ)) := by rw [hsin_eq]; ring
  rw [htrig_eq, intervalIntegral.integral_const_mul] at hq
  rw [intervalIntegral.integral_sub
    (f := fun θ => Real.cos ((Int.natAbs ((k : ℤ) - (m : ℤ)) : ℝ) * θ))
    (g := fun θ => Real.cos (((k + m + 2 : ℕ) : ℝ) * θ))
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 π)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 π),
    integral_cos_nat_mul_Ioc, integral_cos_nat_mul_Ioc] at hq
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, sub_zero] at hq
  have hiff : Int.natAbs ((k : ℤ) - (m : ℤ)) = 0 ↔ k = m := by omega
  by_cases hkm : k = m
  · rw [if_pos (hiff.mpr hkm)] at hq
    rw [if_pos hkm]
    have : π⁻¹ * (((k : ℝ) + 1) / 2 * π) = ((k : ℝ) + 1) / 2 := by field_simp [pi_ne_zero]
    linarith
  · rw [if_neg (mt hiff.mp hkm)] at hq
    rw [if_neg hkm]
    linarith

end ChebyshevOrthog

/-! ### Section 3: Explicit `m`-Growth Bounds & Quadratic Edge Vanishing of `defect` -/

section GrowthBounds

/-- Elementary 2-step Chebyshev `T_n` and `U_n` derivative bounds on `|t| ≤ B` (`B ≥ 1`). -/
theorem chebT_deriv_bounds {B : ℝ} (hB : 1 ≤ B) :
    ∀ (n : ℕ) (t : ℝ), |t| ≤ B →
      |(T ℝ (n : ℤ)).eval t| ≤ (4 * B) ^ n ∧
      |(T ℝ (n : ℤ)).derivative.eval t| ≤ ((n : ℝ) + 1) * (4 * B) ^ n ∧
      |(T ℝ (n : ℤ)).derivative.derivative.eval t| ≤ ((n : ℝ) + 1) ^ 2 * (4 * B) ^ n ∧
      |(T ℝ (n : ℤ)).derivative.derivative.derivative.eval t| ≤ ((n : ℝ) + 1) ^ 3 * (4 * B) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    have h4B : 4 ≤ 4 * B := by linarith
    match n with
    | 0 => simp [T_zero]
    | 1 =>
      simp only [Nat.cast_one, T_one, Polynomial.eval_X, pow_one, Polynomial.derivative_X,
        Polynomial.eval_one, Polynomial.derivative_one, Polynomial.eval_zero, abs_zero]
      exact ⟨by linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩
    | k + 2 =>
      have hrec : T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * T ℝ ((k + 1 : ℕ) : ℤ) - T ℝ (k : ℤ) := by
        simpa [Nat.cast_add, add_assoc] using T_add_two ℝ (k : ℤ)
      have h1 := ih (k + 1) (by omega) t ht
      have h0 := ih k (by omega) t ht
      have hpow0 : 0 ≤ (4 * B) ^ k := by positivity
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hd1 : (T ℝ ((k + 2 : ℕ) : ℤ)).derivative =
          2 * T ℝ ((k + 1 : ℕ) : ℤ) + 2 * Polynomial.X * (T ℝ ((k + 1 : ℕ) : ℤ)).derivative -
            (T ℝ (k : ℤ)).derivative := by
        rw [hrec]; simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
      have hd2 : (T ℝ ((k + 2 : ℕ) : ℤ)).derivative.derivative =
          4 * (T ℝ ((k + 1 : ℕ) : ℤ)).derivative +
            2 * Polynomial.X * (T ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative -
            (T ℝ (k : ℤ)).derivative.derivative := by
        rw [hd1]; simp [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul]; ring
      have hd3 : (T ℝ ((k + 2 : ℕ) : ℤ)).derivative.derivative.derivative =
          6 * (T ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative +
            2 * Polynomial.X * (T ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.derivative -
            (T ℝ (k : ℤ)).derivative.derivative.derivative := by
        rw [hd2]; simp [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul]; ring
      have hB2 : 1 ≤ B ^ 2 := by nlinarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrec]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        have := abs_sub (2 * t * (T ℝ ((k + 1 : ℕ) : ℤ)).eval t) ((T ℝ (k : ℤ)).eval t)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        have hm : 2 * |t| * |(T ℝ ((k + 1 : ℕ) : ℤ)).eval t| ≤ 2 * B * (4 * B) ^ (k + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) h1.1 (abs_nonneg _) (by positivity)
        have : (4 * B) ^ (k + 2) = 16 * B ^ 2 * (4 * B) ^ k := by rw [pow_succ, pow_succ]; ring
        have : (4 * B) ^ (k + 1) = 4 * B * (4 * B) ^ k := by rw [pow_succ]; ring
        nlinarith [h0.1]
      · rw [hd1]; simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X]
        refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm : 2 * |t| * |(T ℝ ((k + 1 : ℕ) : ℤ)).derivative.eval t| ≤
            2 * B * ((((k + 1 : ℕ) : ℝ) + 1) * (4 * B) ^ (k + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) h1.2.1 (abs_nonneg _) (by positivity)
        have hp1 : (4 * B) ^ (k + 1) = 4 * B * (4 * B) ^ k := by rw [pow_succ]; ring
        have hp2 : (4 * B) ^ (k + 2) = 16 * B ^ 2 * (4 * B) ^ k := by rw [pow_succ, pow_succ]; ring
        have hstep : 2 * |(T ℝ ((k + 1 : ℕ) : ℤ)).eval t| +
              2 * |t| * |(T ℝ ((k + 1 : ℕ) : ℤ)).derivative.eval t| +
              |(T ℝ (k : ℤ)).derivative.eval t| ≤
            (8 * B + 8 * B ^ 2 * ((k : ℝ) + 2) + ((k : ℝ) + 1)) * (4 * B) ^ k := by
          have h1' := h1.1; have h0' := h0.2.1
          rw [hp1] at hm h1'; push_cast at hm h1' h0' ⊢; linarith
        refine hstep.trans ?_
        rw [hp2]; push_cast
        rw [show ((k : ℝ) + 2 + 1) * (16 * B ^ 2 * (4 * B) ^ k) = (((k : ℝ) + 3) * (16 * B ^ 2)) * (4 * B) ^ k by ring]
        refine mul_le_mul_of_nonneg_right ?_ hpow0
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [mul_nonneg hk0 (zero_le_one.trans hB2)]
      · rw [hd2]; simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X]
        refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm : 2 * |t| * |(T ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.eval t| ≤
            2 * B * ((((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (4 * B) ^ (k + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) h1.2.2.1 (abs_nonneg _) (by positivity)
        have hp1 : (4 * B) ^ (k + 1) = 4 * B * (4 * B) ^ k := by rw [pow_succ]; ring
        have hp2 : (4 * B) ^ (k + 2) = 16 * B ^ 2 * (4 * B) ^ k := by rw [pow_succ, pow_succ]; ring
        have hstep : 4 * |(T ℝ ((k + 1 : ℕ) : ℤ)).derivative.eval t| +
              2 * |t| * |(T ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.eval t| +
              |(T ℝ (k : ℤ)).derivative.derivative.eval t| ≤
            (16 * B * ((k : ℝ) + 2) + 8 * B ^ 2 * ((k : ℝ) + 2) ^ 2 + ((k : ℝ) + 1) ^ 2) * (4 * B) ^ k := by
          have h1' := h1.2.1; have h0' := h0.2.2.1
          rw [hp1] at hm h1'; push_cast at hm h1' h0' ⊢; linarith
        refine hstep.trans ?_
        rw [hp2]; push_cast
        rw [show ((k : ℝ) + 2 + 1) ^ 2 * (16 * B ^ 2 * (4 * B) ^ k) = (((k : ℝ) + 3) ^ 2 * (16 * B ^ 2)) * (4 * B) ^ k by ring]
        refine mul_le_mul_of_nonneg_right ?_ hpow0
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hdiff : ((k : ℝ) + 3) ^ 2 * (16 * B ^ 2) -
            (16 * B * ((k : ℝ) + 2) + 8 * B ^ 2 * ((k : ℝ) + 2) ^ 2 + ((k : ℝ) + 1) ^ 2) =
            (8 * B ^ 2 - 1) * (k : ℝ) ^ 2 + (64 * B ^ 2 - 16 * B - 2) * (k : ℝ) + (112 * B ^ 2 - 32 * B - 1) := by ring
        have c1 : 0 ≤ 8 * B ^ 2 - 1 := by nlinarith
        have c2 : 0 ≤ 64 * B ^ 2 - 16 * B - 2 := by nlinarith
        have c3 : 0 ≤ 112 * B ^ 2 - 32 * B - 1 := by nlinarith
        nlinarith [mul_nonneg c1 (sq_nonneg (k : ℝ)), mul_nonneg c2 hk0]
      · rw [hd3]; simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X]
        refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm : 2 * |t| * |(T ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.derivative.eval t| ≤
            2 * B * ((((k + 1 : ℕ) : ℝ) + 1) ^ 3 * (4 * B) ^ (k + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) h1.2.2.2 (abs_nonneg _) (by positivity)
        have hp1 : (4 * B) ^ (k + 1) = 4 * B * (4 * B) ^ k := by rw [pow_succ]; ring
        have hp2 : (4 * B) ^ (k + 2) = 16 * B ^ 2 * (4 * B) ^ k := by rw [pow_succ, pow_succ]; ring
        have hstep : 6 * |(T ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.eval t| +
              2 * |t| * |(T ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.derivative.eval t| +
              |(T ℝ (k : ℤ)).derivative.derivative.derivative.eval t| ≤
            (24 * B * ((k : ℝ) + 2) ^ 2 + 8 * B ^ 2 * ((k : ℝ) + 2) ^ 3 + ((k : ℝ) + 1) ^ 3) * (4 * B) ^ k := by
          have h1' := h1.2.2.1; have h0' := h0.2.2.2
          rw [hp1] at hm h1'; push_cast at hm h1' h0' ⊢; linarith
        refine hstep.trans ?_
        rw [hp2]; push_cast
        rw [show ((k : ℝ) + 2 + 1) ^ 3 * (16 * B ^ 2 * (4 * B) ^ k) = (((k : ℝ) + 3) ^ 3 * (16 * B ^ 2)) * (4 * B) ^ k by ring]
        refine mul_le_mul_of_nonneg_right ?_ hpow0
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hdiff : ((k : ℝ) + 3) ^ 3 * (16 * B ^ 2) -
            (24 * B * ((k : ℝ) + 2) ^ 2 + 8 * B ^ 2 * ((k : ℝ) + 2) ^ 3 + ((k : ℝ) + 1) ^ 3) =
            (8 * B ^ 2 - 1) * (k : ℝ) ^ 3 + (96 * B ^ 2 - 24 * B - 3) * (k : ℝ) ^ 2 +
              (336 * B ^ 2 - 96 * B - 3) * (k : ℝ) + (368 * B ^ 2 - 96 * B - 1) := by ring
        have c1 : 0 ≤ 8 * B ^ 2 - 1 := by nlinarith
        have c2 : 0 ≤ 96 * B ^ 2 - 24 * B - 3 := by nlinarith
        have c3 : 0 ≤ 336 * B ^ 2 - 96 * B - 3 := by nlinarith
        have c4 : 0 ≤ 368 * B ^ 2 - 96 * B - 1 := by nlinarith
        nlinarith [mul_nonneg c1 (pow_nonneg hk0 3), mul_nonneg c2 (sq_nonneg (k : ℝ)), mul_nonneg c3 hk0]

theorem chebU_deriv_bounds {B : ℝ} (hB : 1 ≤ B) :
    ∀ (n : ℕ) (t : ℝ), |t| ≤ B →
      |(U ℝ (n : ℤ)).eval t| ≤ (4 * B) ^ n ∧
      |(U ℝ (n : ℤ)).derivative.eval t| ≤ 2 * ((n : ℝ) + 1) * (4 * B) ^ n ∧
      |(U ℝ (n : ℤ)).derivative.derivative.eval t| ≤ 2 * ((n : ℝ) + 1) ^ 2 * (4 * B) ^ n ∧
      |(U ℝ (n : ℤ)).derivative.derivative.derivative.eval t| ≤ 2 * ((n : ℝ) + 1) ^ 3 * (4 * B) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    match n with
    | 0 => simp [U_zero]
    | 1 =>
      simp only [Nat.cast_one, U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        pow_one, Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, Polynomial.derivative_X,
        mul_one, zero_add, Polynomial.eval_zero, abs_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact ⟨by linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩
    | k + 2 =>
      have hrec : U ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * U ℝ ((k + 1 : ℕ) : ℤ) - U ℝ (k : ℤ) := by
        simpa [Nat.cast_add, add_assoc] using U_add_two ℝ (k : ℤ)
      have h1 := ih (k + 1) (by omega) t ht
      have h0 := ih k (by omega) t ht
      have hpow0 : 0 ≤ (4 * B) ^ k := by positivity
      have hB2 : 1 ≤ B ^ 2 := by nlinarith
      have hd1 : (U ℝ ((k + 2 : ℕ) : ℤ)).derivative =
          2 * U ℝ ((k + 1 : ℕ) : ℤ) + 2 * Polynomial.X * (U ℝ ((k + 1 : ℕ) : ℤ)).derivative -
            (U ℝ (k : ℤ)).derivative := by
        rw [hrec]; simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
      have hd2 : (U ℝ ((k + 2 : ℕ) : ℤ)).derivative.derivative =
          4 * (U ℝ ((k + 1 : ℕ) : ℤ)).derivative +
            2 * Polynomial.X * (U ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative -
            (U ℝ (k : ℤ)).derivative.derivative := by
        rw [hd1]; simp [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul]; ring
      have hd3 : (U ℝ ((k + 2 : ℕ) : ℤ)).derivative.derivative.derivative =
          6 * (U ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative +
            2 * Polynomial.X * (U ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.derivative -
            (U ℝ (k : ℤ)).derivative.derivative.derivative := by
        rw [hd2]; simp [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrec]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        have ha := abs_sub (2 * t * (U ℝ ((k + 1 : ℕ) : ℤ)).eval t) ((U ℝ (k : ℤ)).eval t)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
        have hm : 2 * |t| * |(U ℝ ((k + 1 : ℕ) : ℤ)).eval t| ≤ 2 * B * (4 * B) ^ (k + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) h1.1 (abs_nonneg _) (by positivity)
        have hp1 : (4 * B) ^ (k + 1) = 4 * B * (4 * B) ^ k := by rw [pow_succ]; ring
        have hp2 : (4 * B) ^ (k + 2) = 16 * B ^ 2 * (4 * B) ^ k := by rw [pow_succ, pow_succ]; ring
        nlinarith [h0.1]
      · rw [hd1]; simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X]
        refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm : 2 * |t| * |(U ℝ ((k + 1 : ℕ) : ℤ)).derivative.eval t| ≤
            2 * B * (2 * (((k + 1 : ℕ) : ℝ) + 1) * (4 * B) ^ (k + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) h1.2.1 (abs_nonneg _) (by positivity)
        have hp1 : (4 * B) ^ (k + 1) = 4 * B * (4 * B) ^ k := by rw [pow_succ]; ring
        have hp2 : (4 * B) ^ (k + 2) = 16 * B ^ 2 * (4 * B) ^ k := by rw [pow_succ, pow_succ]; ring
        have hstep : 2 * |(U ℝ ((k + 1 : ℕ) : ℤ)).eval t| +
              2 * |t| * |(U ℝ ((k + 1 : ℕ) : ℤ)).derivative.eval t| +
              |(U ℝ (k : ℤ)).derivative.eval t| ≤
            (8 * B + 16 * B ^ 2 * ((k : ℝ) + 2) + 2 * ((k : ℝ) + 1)) * (4 * B) ^ k := by
          have h1' := h1.1; have h0' := h0.2.1
          rw [hp1] at hm h1'; push_cast at hm h1' h0' ⊢; linarith
        refine hstep.trans ?_
        rw [hp2]; push_cast
        rw [show 2 * ((k : ℝ) + 2 + 1) * (16 * B ^ 2 * (4 * B) ^ k) = (2 * ((k : ℝ) + 3) * (16 * B ^ 2)) * (4 * B) ^ k by ring]
        refine mul_le_mul_of_nonneg_right ?_ hpow0
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [mul_nonneg hk0 (zero_le_one.trans hB2)]
      · rw [hd2]; simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X]
        refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm : 2 * |t| * |(U ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.eval t| ≤
            2 * B * (2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (4 * B) ^ (k + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) h1.2.2.1 (abs_nonneg _) (by positivity)
        have hp1 : (4 * B) ^ (k + 1) = 4 * B * (4 * B) ^ k := by rw [pow_succ]; ring
        have hp2 : (4 * B) ^ (k + 2) = 16 * B ^ 2 * (4 * B) ^ k := by rw [pow_succ, pow_succ]; ring
        have hstep : 4 * |(U ℝ ((k + 1 : ℕ) : ℤ)).derivative.eval t| +
              2 * |t| * |(U ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.eval t| +
              |(U ℝ (k : ℤ)).derivative.derivative.eval t| ≤
            (32 * B * ((k : ℝ) + 2) + 16 * B ^ 2 * ((k : ℝ) + 2) ^ 2 + 2 * ((k : ℝ) + 1) ^ 2) * (4 * B) ^ k := by
          have h1' := h1.2.1; have h0' := h0.2.2.1
          rw [hp1] at hm h1'; push_cast at hm h1' h0' ⊢; linarith
        refine hstep.trans ?_
        rw [hp2]; push_cast
        rw [show 2 * ((k : ℝ) + 2 + 1) ^ 2 * (16 * B ^ 2 * (4 * B) ^ k) = (2 * ((k : ℝ) + 3) ^ 2 * (16 * B ^ 2)) * (4 * B) ^ k by ring]
        refine mul_le_mul_of_nonneg_right ?_ hpow0
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hdiff : 2 * ((k : ℝ) + 3) ^ 2 * (16 * B ^ 2) -
            (32 * B * ((k : ℝ) + 2) + 16 * B ^ 2 * ((k : ℝ) + 2) ^ 2 + 2 * ((k : ℝ) + 1) ^ 2) =
            (16 * B ^ 2 - 2) * (k : ℝ) ^ 2 + (128 * B ^ 2 - 32 * B - 4) * (k : ℝ) + (224 * B ^ 2 - 64 * B - 2) := by ring
        have c1 : 0 ≤ 16 * B ^ 2 - 2 := by nlinarith
        have c2 : 0 ≤ 128 * B ^ 2 - 32 * B - 4 := by nlinarith
        have c3 : 0 ≤ 224 * B ^ 2 - 64 * B - 2 := by nlinarith
        nlinarith [mul_nonneg c1 (sq_nonneg (k : ℝ)), mul_nonneg c2 hk0]
      · rw [hd3]; simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X]
        refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm : 2 * |t| * |(U ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.derivative.eval t| ≤
            2 * B * (2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 3 * (4 * B) ^ (k + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) h1.2.2.2 (abs_nonneg _) (by positivity)
        have hp1 : (4 * B) ^ (k + 1) = 4 * B * (4 * B) ^ k := by rw [pow_succ]; ring
        have hp2 : (4 * B) ^ (k + 2) = 16 * B ^ 2 * (4 * B) ^ k := by rw [pow_succ, pow_succ]; ring
        have hstep : 6 * |(U ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.eval t| +
              2 * |t| * |(U ℝ ((k + 1 : ℕ) : ℤ)).derivative.derivative.derivative.eval t| +
              |(U ℝ (k : ℤ)).derivative.derivative.derivative.eval t| ≤
            (48 * B * ((k : ℝ) + 2) ^ 2 + 16 * B ^ 2 * ((k : ℝ) + 2) ^ 3 + 2 * ((k : ℝ) + 1) ^ 3) * (4 * B) ^ k := by
          have h1' := h1.2.2.1; have h0' := h0.2.2.2
          rw [hp1] at hm h1'; push_cast at hm h1' h0' ⊢; linarith
        refine hstep.trans ?_
        rw [hp2]; push_cast
        rw [show 2 * ((k : ℝ) + 2 + 1) ^ 3 * (16 * B ^ 2 * (4 * B) ^ k) = (2 * ((k : ℝ) + 3) ^ 3 * (16 * B ^ 2)) * (4 * B) ^ k by ring]
        refine mul_le_mul_of_nonneg_right ?_ hpow0
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hdiff : 2 * ((k : ℝ) + 3) ^ 3 * (16 * B ^ 2) -
            (48 * B * ((k : ℝ) + 2) ^ 2 + 16 * B ^ 2 * ((k : ℝ) + 2) ^ 3 + 2 * ((k : ℝ) + 1) ^ 3) =
            (16 * B ^ 2 - 2) * (k : ℝ) ^ 3 + (192 * B ^ 2 - 48 * B - 6) * (k : ℝ) ^ 2 +
              (672 * B ^ 2 - 192 * B - 6) * (k : ℝ) + (736 * B ^ 2 - 192 * B - 2) := by ring
        have c1 : 0 ≤ 16 * B ^ 2 - 2 := by nlinarith
        have c2 : 0 ≤ 192 * B ^ 2 - 48 * B - 6 := by nlinarith
        have c3 : 0 ≤ 672 * B ^ 2 - 192 * B - 6 := by nlinarith
        have c4 : 0 ≤ 736 * B ^ 2 - 192 * B - 2 := by nlinarith
        nlinarith [mul_nonneg c1 (pow_nonneg hk0 3), mul_nonneg c2 (sq_nonneg (k : ℝ)), mul_nonneg c3 hk0]

/-- Wall ratio growth base `R_w(lam) = 4 * (wall lam / bohrRawRadius lam + 1) > 4`. -/
def wallChebBase (lam : ℝ) : ℝ := 4 * (wall lam / bohrRawRadius lam + 1)

theorem wallChebBase_gt_four {lam : ℝ} (hl : 0 < lam) : 4 < wallChebBase lam := by
  unfold wallChebBase
  have ha := radius_pos hl
  have hw := wall_pos hl
  have : 0 < wall lam / bohrRawRadius lam := div_pos hw ha
  linarith

theorem wallChebBase_gt_one {lam : ℝ} (hl : 0 < lam) : 1 < wallChebBase lam := by
  linarith [wallChebBase_gt_four hl]

/-- Explicit `C³` norm bound on `lift lam (bohrWardTraceMode lam m)` on `[-wall lam, wall lam]`. -/
theorem lift_traceMode_c3_bounds {lam : ℝ} (hl : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ x : ℝ, |x| ≤ wall lam →
      |lift lam (bohrWardTraceMode lam m) x| ≤ C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m ∧
      |deriv (lift lam (bohrWardTraceMode lam m)) x| ≤ C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m ∧
      |deriv (deriv (lift lam (bohrWardTraceMode lam m))) x| ≤ C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m ∧
      |deriv (deriv (deriv (lift lam (bohrWardTraceMode lam m)))) x| ≤ C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m := by
  let a := bohrRawRadius lam
  have ha : 0 < a := radius_pos hl
  let B : ℝ := wall lam / a + 1
  have hB : 1 ≤ B := by dsimp only [B]; linarith [div_pos (wall_pos hl) ha]
  have hR : wallChebBase lam = 4 * B := rfl
  -- Factor `lift lam (bohrWardTraceMode lam m) x = pref x * U_m(x / a)` where `pref` is `m`-independent and `C³`!
  let pref (x : ℝ) : ℝ := W (wall lam) x ^ 2 * bohrRawQProfile lam x * a⁻¹ / safe lam x
  have hpref_smooth : ContDiff ℝ 3 pref := by
    have hq : ContDiff ℝ 3 (bohrRawQProfile lam) := (bohr_raw_q_profile_smooth hl).of_le (by norm_num)
    have hw : ContDiff ℝ 3 (W (wall lam)) := by unfold W; fun_prop
    have ht : ContDiff ℝ 3 (gap lam) :=
      (show ContDiff ℝ 3 smoothTransition from smoothTransition.contDiff (n := 3)).comp
        (show ContDiff ℝ 3 (fun x : ℝ => x ^ 2 - a ^ 2) by fun_prop)
    exact (((hw.pow 2).mul hq).mul contDiff_const).div (((hw.mul hq).pow 2).add ht)
      (fun x => (safe_pos hl x).ne')
  have hK : IsCompact (Icc (-wall lam) (wall lam)) := isCompact_Icc
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hpref_smooth.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hpref_smooth.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn
    ((hpref_smooth.of_le (by norm_num) : ContDiff ℝ 2 pref).continuous_iteratedDeriv 2 le_rfl).continuousOn
  obtain ⟨M3, hM3⟩ := hK.exists_bound_of_continuousOn
    (hpref_smooth.continuous_iteratedDeriv 3 le_rfl).continuousOn
  let M := max (max (max (max M0 M1) M2) M3) 0 + 1
  have hM : 0 < M := by positivity
  have hM0' : ∀ x, |x| ≤ wall lam → |pref x| ≤ M := fun x hx =>
    (hM0 x (abs_le.mp hx)).trans (by dsimp only [M]; linarith [le_max_left M0 M1, le_max_left (max M0 M1) M2, le_max_left (max (max M0 M1) M2) M3, le_max_left (max (max (max M0 M1) M2) M3) 0])
  have hM1' : ∀ x, |x| ≤ wall lam → |deriv pref x| ≤ M := fun x hx =>
    (hM1 x (abs_le.mp hx)).trans (by dsimp only [M]; linarith [le_max_right M0 M1, le_max_left (max M0 M1) M2, le_max_left (max (max M0 M1) M2) M3, le_max_left (max (max (max M0 M1) M2) M3) 0])
  have hM2' : ∀ x, |x| ≤ wall lam → |deriv (deriv pref) x| ≤ M := fun x hx => by
    have h2 := hM2 x (abs_le.mp hx)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    exact h2.trans (by dsimp only [M]; linarith [le_max_right (max M0 M1) M2, le_max_left (max (max M0 M1) M2) M3, le_max_left (max (max (max M0 M1) M2) M3) 0])
  have hM3' : ∀ x, |x| ≤ wall lam → |deriv (deriv (deriv pref)) x| ≤ M := fun x hx => by
    have h3 := hM3 x (abs_le.mp hx)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h3
    exact h3.trans (by dsimp only [M]; linarith [le_max_right (max (max M0 M1) M2) M3, le_max_left (max (max (max M0 M1) M2) M3) 0])
  let K_a := max 1 (a⁻¹)
  have hKa : 1 ≤ K_a := le_max_left _ _
  refine ⟨16 * M * K_a ^ 3, by positivity, fun m x hx => ?_⟩
  let g (z : ℝ) : ℝ := (U ℝ (m : ℤ)).eval (z / a)
  have heq : lift lam (bohrWardTraceMode lam m) = fun z => pref z * g z := by
    funext z; unfold lift; rw [arcs_traceMode_eq hl m z]; dsimp only [pref, g]; ring
  have hxt : |x / a| ≤ B := by
    rw [abs_div, abs_of_pos ha]
    have : |x| / a ≤ wall lam / a := div_le_div_of_nonneg_right hx ha.le
    dsimp only [B]; linarith
  have hU := chebU_deriv_bounds hB m (x / a) hxt
  have hg1 : deriv g = fun z => a⁻¹ * (U ℝ (m : ℤ)).derivative.eval (z / a) := by
    funext z
    have h := (((U ℝ (m : ℤ)).hasDerivAt (z / a)).comp z ((hasDerivAt_id z).div_const a))
    have hd := h.deriv
    dsimp only [Function.comp_def, id_eq] at hd
    rw [hd]; ring
  have hg2 : deriv (deriv g) = fun z => a⁻¹ ^ 2 * (U ℝ (m : ℤ)).derivative.derivative.eval (z / a) := by
    rw [hg1]; funext z
    have h := ((((U ℝ (m : ℤ)).derivative.hasDerivAt (z / a)).comp z ((hasDerivAt_id z).div_const a)).const_mul a⁻¹)
    have hd := h.deriv
    dsimp only [Function.comp_def, id_eq] at hd
    rw [hd]; ring
  have hg3 : deriv (deriv (deriv g)) = fun z => a⁻¹ ^ 3 * (U ℝ (m : ℤ)).derivative.derivative.derivative.eval (z / a) := by
    rw [hg2]; funext z
    have h := ((((U ℝ (m : ℤ)).derivative.derivative.hasDerivAt (z / a)).comp z ((hasDerivAt_id z).div_const a)).const_mul (a⁻¹ ^ 2))
    have hd := h.deriv
    dsimp only [Function.comp_def, id_eq] at hd
    rw [hd]; ring
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hga0 : |g x| ≤ 2 * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m := by
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := one_le_pow₀ hm1_ge
    have h12 : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 3 := by linarith
    exact hU.1.trans (le_mul_of_one_le_left (pow_nonneg (by positivity) m) h12)
  have hga1 : |deriv g x| ≤ 2 * K_a * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m := by
    rw [hg1, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    have h1 : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 3 := by
      have : ((m : ℝ) + 1) ^ 1 ≤ ((m : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hm1_ge (by decide)
      simpa using this
    have hka : a⁻¹ ≤ K_a := le_max_right _ _
    calc a⁻¹ * |(U ℝ (m : ℤ)).derivative.eval (x / a)|
        ≤ K_a * (2 * ((m : ℝ) + 1) * (4 * B) ^ m) :=
          mul_le_mul hka hU.2.1 (abs_nonneg _) (by positivity)
      _ = 2 * K_a * ((m : ℝ) + 1) * (4 * B) ^ m := by ring
      _ ≤ 2 * K_a * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
  have hga2 : |deriv (deriv g) x| ≤ 2 * K_a ^ 2 * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m := by
    rw [hg2, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ha) 2)]
    have h1 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hm1_ge (by decide)
    have hka : a⁻¹ ^ 2 ≤ K_a ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr ha.le) (le_max_right _ _) 2
    calc a⁻¹ ^ 2 * |(U ℝ (m : ℤ)).derivative.derivative.eval (x / a)|
        ≤ K_a ^ 2 * (2 * ((m : ℝ) + 1) ^ 2 * (4 * B) ^ m) :=
          mul_le_mul hka hU.2.2.1 (abs_nonneg _) (by positivity)
      _ = 2 * K_a ^ 2 * ((m : ℝ) + 1) ^ 2 * (4 * B) ^ m := by ring
      _ ≤ 2 * K_a ^ 2 * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
  have hga3 : |deriv (deriv (deriv g)) x| ≤ 2 * K_a ^ 3 * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m := by
    rw [hg3, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ha) 3)]
    have hka : a⁻¹ ^ 3 ≤ K_a ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr ha.le) (le_max_right _ _) 3
    calc a⁻¹ ^ 3 * |(U ℝ (m : ℤ)).derivative.derivative.derivative.eval (x / a)|
        ≤ K_a ^ 3 * (2 * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) :=
          mul_le_mul hka hU.2.2.2 (abs_nonneg _) (by positivity)
      _ = 2 * K_a ^ 3 * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m := by ring
  have hg_sm : ContDiff ℝ 3 g := by
    have hp : ContDiff ℝ 3 (fun t : ℝ => (U ℝ (m : ℤ)).eval t) := by
      simpa only [Polynomial.coe_aeval_eq_eval] using (U ℝ (m : ℤ)).contDiff_aeval (𝕜 := ℝ) 3
    exact hp.comp (contDiff_id.div_const a)
  have hd_prod1 : deriv (fun z => pref z * g z) = fun z => deriv pref z * g z + pref z * deriv g z := by
    funext z
    exact (((hpref_smooth.differentiable (by norm_num) z).hasDerivAt).mul
      ((hg_sm.differentiable (by norm_num) z).hasDerivAt)).deriv
  have hd_prod2 : deriv (deriv (fun z => pref z * g z)) =
      fun z => deriv (deriv pref) z * g z + 2 * deriv pref z * deriv g z + pref z * deriv (deriv g) z := by
    rw [hd_prod1]; funext z
    have hp1 : ContDiff ℝ 2 (deriv pref) := (show ContDiff ℝ (2 + 1) pref by simpa using hpref_smooth).deriv'
    have hg1' : ContDiff ℝ 2 (deriv g) := (show ContDiff ℝ (2 + 1) g by simpa using hg_sm).deriv'
    have h1 := ((hp1.differentiable (by norm_num) z).hasDerivAt).mul ((hg_sm.differentiable (by norm_num) z).hasDerivAt)
    have h2 := ((hpref_smooth.differentiable (by norm_num) z).hasDerivAt).mul ((hg1'.differentiable (by norm_num) z).hasDerivAt)
    have hd := (h1.add h2).deriv
    change deriv (deriv pref * g + pref * deriv g) z = _
    rw [hd]; ring
  have hd_prod3 : deriv (deriv (deriv (fun z => pref z * g z))) =
      fun z => deriv (deriv (deriv pref)) z * g z + 3 * deriv (deriv pref) z * deriv g z +
        3 * deriv pref z * deriv (deriv g) z + pref z * deriv (deriv (deriv g)) z := by
    rw [hd_prod2]; funext z
    have hp1 : ContDiff ℝ 2 (deriv pref) := (show ContDiff ℝ (2 + 1) pref by simpa using hpref_smooth).deriv'
    have hp2 : ContDiff ℝ 1 (deriv (deriv pref)) := (show ContDiff ℝ (1 + 1) (deriv pref) by simpa using hp1).deriv'
    have hg1' : ContDiff ℝ 2 (deriv g) := (show ContDiff ℝ (2 + 1) g by simpa using hg_sm).deriv'
    have hg2' : ContDiff ℝ 1 (deriv (deriv g)) := (show ContDiff ℝ (1 + 1) (deriv g) by simpa using hg1').deriv'
    have h1 := ((hp2.differentiable (by norm_num) z).hasDerivAt).mul ((hg_sm.differentiable (by norm_num) z).hasDerivAt)
    have h2 := (((hp1.differentiable (by norm_num) z).hasDerivAt).const_mul 2).mul ((hg1'.differentiable (by norm_num) z).hasDerivAt)
    have h3 := ((hpref_smooth.differentiable (by norm_num) z).hasDerivAt).mul ((hg2'.differentiable (by norm_num) z).hasDerivAt)
    have hd := ((h1.add h2).add h3).deriv
    change deriv (deriv (deriv pref) * g + (fun y => 2 * deriv pref y) * deriv g + pref * deriv (deriv g)) z = _
    rw [hd]; ring
  rw [heq, hR]
  have hK1 : 1 ≤ K_a ^ 3 := one_le_pow₀ hKa
  have hK2 : K_a ≤ K_a ^ 3 := by
    have : K_a ^ 1 ≤ K_a ^ 3 := pow_le_pow_right₀ hKa (by decide)
    simpa using this
  have hK3 : K_a ^ 2 ≤ K_a ^ 3 := pow_le_pow_right₀ hKa (by decide)
  have hpow : 0 ≤ ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul]
    have hm0 := mul_le_mul (hM0' x hx) hga0 (abs_nonneg _) hM.le
    calc |pref x| * |g x| ≤ M * (2 * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) := hm0
      _ = (2 * M * 1) * (((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) := by ring
      _ ≤ (16 * M * K_a ^ 3) * (((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) :=
          mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ 16 * M)]) hpow
      _ = _ := by ring
  · rw [hd_prod1]
    have h1 := mul_le_mul (hM1' x hx) hga0 (abs_nonneg _) hM.le
    have h2 := mul_le_mul (hM0' x hx) hga1 (abs_nonneg _) hM.le
    have htri : |deriv pref x * g x + pref x * deriv g x| ≤
        M * (2 * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) + M * (2 * K_a * ((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]; exact add_le_add h1 h2
    have hcoef : 2 * M * 1 + 2 * M * K_a ≤ 16 * M * K_a ^ 3 := by
      have c1 := mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ 2 * M)
      have c2 := mul_le_mul_of_nonneg_left hK2 (by positivity : (0 : ℝ) ≤ 2 * M)
      linarith [mul_nonneg hM.le (pow_nonneg (by linarith : (0 : ℝ) ≤ K_a) 3)]
    calc _ ≤ (2 * M * 1 + 2 * M * K_a) * (((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) := by
            linarith [htri]
      _ ≤ (16 * M * K_a ^ 3) * (((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) := mul_le_mul_of_nonneg_right hcoef hpow
      _ = _ := by ring
  · rw [hd_prod2]
    have h1 := mul_le_mul (hM2' x hx) hga0 (abs_nonneg _) hM.le
    have h2 := mul_le_mul (hM1' x hx) hga1 (abs_nonneg _) hM.le
    have h3 := mul_le_mul (hM0' x hx) hga2 (abs_nonneg _) hM.le
    have htri : |deriv (deriv pref) x * g x + 2 * deriv pref x * deriv g x + pref x * deriv (deriv g) x| ≤
        |deriv (deriv pref) x| * |g x| + 2 * |deriv pref x| * |deriv g x| + |pref x| * |deriv (deriv g) x| := by
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcoef : 2 * M * 1 + 4 * M * K_a + 2 * M * K_a ^ 2 ≤ 16 * M * K_a ^ 3 := by
      have c1 := mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ 2 * M)
      have c2 := mul_le_mul_of_nonneg_left hK2 (by positivity : (0 : ℝ) ≤ 4 * M)
      have c3 := mul_le_mul_of_nonneg_left hK3 (by positivity : (0 : ℝ) ≤ 2 * M)
      linarith [mul_nonneg hM.le (pow_nonneg (by linarith : (0 : ℝ) ≤ K_a) 3)]
    calc _ ≤ (2 * M * 1 + 4 * M * K_a + 2 * M * K_a ^ 2) * (((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) := by
            linarith [htri, h1, h2, h3]
      _ ≤ (16 * M * K_a ^ 3) * (((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) := mul_le_mul_of_nonneg_right hcoef hpow
      _ = _ := by ring
  · rw [hd_prod3]
    have h1 := mul_le_mul (hM3' x hx) hga0 (abs_nonneg _) hM.le
    have h2 := mul_le_mul (hM2' x hx) hga1 (abs_nonneg _) hM.le
    have h3 := mul_le_mul (hM1' x hx) hga2 (abs_nonneg _) hM.le
    have h4 := mul_le_mul (hM0' x hx) hga3 (abs_nonneg _) hM.le
    have htri : |deriv (deriv (deriv pref)) x * g x + 3 * deriv (deriv pref) x * deriv g x +
          3 * deriv pref x * deriv (deriv g) x + pref x * deriv (deriv (deriv g)) x| ≤
        |deriv (deriv (deriv pref)) x| * |g x| + 3 * |deriv (deriv pref) x| * |deriv g x| +
          3 * |deriv pref x| * |deriv (deriv g) x| + |pref x| * |deriv (deriv (deriv g)) x| := by
      refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans_eq ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hcoef : 2 * M * 1 + 6 * M * K_a + 6 * M * K_a ^ 2 + 2 * M * K_a ^ 3 ≤ 16 * M * K_a ^ 3 := by
      have c1 := mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ 2 * M)
      have c2 := mul_le_mul_of_nonneg_left hK2 (by positivity : (0 : ℝ) ≤ 6 * M)
      have c3 := mul_le_mul_of_nonneg_left hK3 (by positivity : (0 : ℝ) ≤ 6 * M)
      linarith
    calc _ ≤ (2 * M * 1 + 6 * M * K_a + 6 * M * K_a ^ 2 + 2 * M * K_a ^ 3) * (((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) := by
            linarith [htri, h1, h2, h3, h4]
      _ ≤ (16 * M * K_a ^ 3) * (((m : ℝ) + 1) ^ 3 * (4 * B) ^ m) := mul_le_mul_of_nonneg_right hcoef hpow
      _ = _ := by ring

/-- Explicit `square (wall lam) K (chord v)` from a uniform `C³` bound on `v`. -/
theorem square_chord_of_deriv3_le {b K : ℝ} (hK : 0 ≤ K) {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v)
    (h3 : ∀ x, |x| ≤ b → |deriv (deriv (deriv v)) x| ≤ K) :
    square b K (chord v) := by
  intro x hx y hy u hu w hw
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hdv2 : ContDiff ℝ 2 (deriv v) := (show ContDiff ℝ (2 + 1) v by simpa using hv).deriv'
  have hdv1 : ContDiff ℝ 1 (deriv (deriv v)) := (show ContDiff ℝ (1 + 1) (deriv v) by simpa using hdv2).deriv'
  have hlip2 : Lip b K (deriv (deriv v)) :=
    lip_diff (fun z => (hdv1.differentiable one_ne_zero z).hasDerivAt) h3
  -- `chord v x u - chord v y u = ∫ t, (deriv v (line x u t) - deriv v (line y u t)) dt`
  -- `= (x - y) * ∫ t, (1 - t) * (∫ s, v'' (line (line y u t) (line x u t) s) ds) dt`!
  have hrep : ∀ z, |z| ≤ b →
      chord v x z - chord v y z =
        (x - y) * ∫ t, (1 - t) * chord (deriv v) (line x z t) (line y z t) ∂seg := fun z hz => by
    unfold chord
    rw [← integral_sub (on_seg.int (by unfold line; fun_prop : Continuous fun t => deriv v (line x z t)))
      (on_seg.int (by unfold line; fun_prop : Continuous fun t => deriv v (line y z t))),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hcm := chord_mul (hdv2.of_le (by norm_num)) (line x z t) (line y z t)
    have hline_diff : line x z t - line y z t = (1 - t) * (x - y) := by unfold line; ring
    rw [hline_diff] at hcm
    calc deriv v (line x z t) - deriv v (line y z t)
        = (1 - t) * (x - y) * chord (deriv v) (line x z t) (line y z t) := hcm.symm
      _ = (x - y) * ((1 - t) * chord (deriv v) (line x z t) (line y z t)) := by ring
  dsimp only
  rw [hrep u hu, hrep w hw, ← mul_sub, abs_mul, show K * |x - y| * |u - w| = |x - y| * (K * |u - w|) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi_u : Integrable (fun t => (1 - t) * chord (deriv v) (line x u t) (line y u t)) seg :=
    on_seg.int ((continuous_const.sub continuous_id).mul
      ((chord_cont (hdv2.of_le (by norm_num))).comp
        ((by unfold line; fun_prop : Continuous fun t => line x u t).prodMk
          (by unfold line; fun_prop : Continuous fun t => line y u t))))
  have hi_w : Integrable (fun t => (1 - t) * chord (deriv v) (line x w t) (line y w t)) seg :=
    on_seg.int ((continuous_const.sub continuous_id).mul
      ((chord_cont (hdv2.of_le (by norm_num))).comp
        ((by unfold line; fun_prop : Continuous fun t => line x w t).prodMk
          (by unfold line; fun_prop : Continuous fun t => line y w t))))
  rw [← integral_sub hi_u hi_w, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := K * |u - w|) ?_).trans_eq (by rw [probReal_univ, mul_one])
  filter_upwards [show ∀ᵐ t ∂seg, t ∈ Ioc (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h1t : 1 - t ≤ 1 := by linarith [ht.1]
  have hlxu : |line x u t| ≤ b := line_mem hx hu ht
  have hlyu : |line y u t| ≤ b := line_mem hy hu ht
  have hlxw : |line x w t| ≤ b := line_mem hx hw ht
  have hlyw : |line y w t| ≤ b := line_mem hy hw ht
  have hdiff_ch : |chord (deriv v) (line x u t) (line y u t) - chord (deriv v) (line x w t) (line y w t)| ≤
      K * |u - w| := by
    unfold chord
    rw [← integral_sub
      (on_seg.int (by unfold line; exact hdv1.continuous.comp (by fun_prop)))
      (on_seg.int (by unfold line; exact hdv1.continuous.comp (by fun_prop))),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K * |u - w|) ?_).trans_eq (by rw [probReal_univ, mul_one])
    filter_upwards [show ∀ᵐ s ∂seg, s ∈ Ioc (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    have h1 := hlip2 _ (line_mem hlxu hlyu hs) _ (line_mem hlxw hlyw hs)
    have hsub_eq : line (line x u t) (line y u t) s - line (line x w t) (line y w t) s = t * (u - w) := by
      unfold line; ring
    rw [hsub_eq, abs_mul, abs_of_pos ht.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2) hK)
  exact (mul_le_of_le_one_left (abs_nonneg _) h1t).trans hdiff_ch

/-- Quadratic vanishing of a `C²` function that vanishes identically on `[-a, a]`. -/
theorem abs_le_sq_of_eq_zero_on_Icc {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hzero : ∀ x, |x| ≤ a → f x = 0)
    (h2 : ∀ x, |x| ≤ b → |deriv (deriv f) x| ≤ M) {x : ℝ} (hx : |x| ≤ b) :
    |f x| ≤ M * (max 0 (|x| - a)) ^ 2 := by
  by_cases hxa : |x| ≤ a
  · rw [hzero x hxa, abs_zero]; positivity
  · push_neg at hxa
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    have hdf1 : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1 + 1) f by simpa using hf).deriv'
    have hder0 : ∀ z, |z| ≤ a → deriv f z = 0 := fun z hz => by
      have hm := match_deriv ha hf1 contDiff_const (fun y hy => hzero y (abs_le.mpr hy)) (abs_le.mp hz)
      simpa using hm
    have hlip_df : Lip b M (deriv f) :=
      lip_diff (fun z => (hdf1.differentiable one_ne_zero z).hasDerivAt) h2
    rcases le_or_gt 0 x with hx0 | hx0
    · have hax : a < x := by rwa [abs_of_nonneg hx0] at hxa
      have hxb : x ≤ b := by rwa [abs_of_nonneg hx0] at hx
      have hdf_bd : ∀ z ∈ Icc a x, |deriv f z| ≤ M * (x - a) := fun z hz => by
        have h1 := hlip_df z (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
          a (abs_le.mpr ⟨by linarith, hab⟩)
        rw [hder0 a (by rw [abs_of_pos ha]), sub_zero, abs_of_nonneg (sub_nonneg.mpr hz.1)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hz.2]) hM)
      have hmvt := (convex_Icc a x).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := deriv f) (fun z _ => (hf1.differentiable one_ne_zero z).hasDerivAt.hasDerivWithinAt)
        hdf_bd (left_mem_Icc.mpr hax.le) (right_mem_Icc.mpr hax.le)
      rw [hzero a (by rw [abs_of_pos ha]), sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hax.le)] at hmvt
      have hmax : max 0 (|x| - a) = x - a := by rw [abs_of_nonneg hx0, max_eq_right (by linarith)]
      rw [hmax, sq]; linarith
    · have hax : x < -a := by rw [abs_of_neg hx0] at hxa; linarith
      have hxb : -b ≤ x := by rw [abs_of_neg hx0] at hx; linarith
      have hdf_bd : ∀ z ∈ Icc x (-a), |deriv f z| ≤ M * (-a - x) := fun z hz => by
        have h1 := hlip_df z (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
          (-a) (abs_le.mpr ⟨by linarith, by linarith⟩)
        have habs_z : |z - (-a)| = -a - z := by
          rw [abs_of_nonpos (by linarith [hz.2])]; ring
        rw [hder0 (-a) (by rw [abs_neg, abs_of_pos ha]), sub_zero, habs_z] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hz.1]) hM)
      have hmvt := (convex_Icc x (-a)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := deriv f) (fun z _ => (hf1.differentiable one_ne_zero z).hasDerivAt.hasDerivWithinAt)
        hdf_bd (right_mem_Icc.mpr hax.le) (left_mem_Icc.mpr hax.le)
      have habs_x : |x - (-a)| = -a - x := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [hzero (-a) (by rw [abs_neg, abs_of_pos ha]), sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        habs_x] at hmvt
      have hmax : max 0 (|x| - a) = -a - x := by rw [abs_of_neg hx0, max_eq_right (by linarith)]; ring
      rw [hmax, sq]; linarith

/-- Each Chebyshev trace mode `bohrWardTraceMode lam m` is `C^4` (in fact a polynomial). -/
theorem bohrWardTraceMode_contDiff4 (lam : ℝ) (m : ℕ) :
    ContDiff ℝ 4 (bohrWardTraceMode lam m) := by
  let P := T ℝ ((m : ℤ) + 1)
  have he : ContDiff ℝ 4 (fun x : ℝ => P.eval x) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) 4
  exact he.comp (contDiff_id.div_const (bohrRawRadius lam))

/-- Explicit `m`-growth bound on `bohrWardModeClipPrice lam m` and `defect` second derivative on `[-wall, wall]`. -/
theorem traceMode_growth_package (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      bohrWardModeClipPrice lam m ≤ C * ((m : ℝ) + 1) ^ 2 * wallChebBase lam ^ m ∧
      (∀ x, |x| ≤ wall lam → |bohrWardTraceMode lam m x| ≤ C * wallChebBase lam ^ m) ∧
      (∀ x, |x| ≤ wall lam → |deriv (bohrWardTraceMode lam m) x| ≤ C * ((m : ℝ) + 1) * wallChebBase lam ^ m) ∧
      (∀ x, |x| ≤ wall lam → |deriv (deriv (bohrWardTraceMode lam m)) x| ≤ C * ((m : ℝ) + 1) ^ 2 * wallChebBase lam ^ m) ∧
      (∀ x, |x| ≤ wall lam → |lift lam (bohrWardTraceMode lam m) x| ≤ C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m) ∧
      (∀ x, |x| ≤ wall lam → |deriv (lift lam (bohrWardTraceMode lam m)) x| ≤ C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m) ∧
      square (wall lam) (C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m) (chord (lift lam (bohrWardTraceMode lam m))) ∧
      (∀ x, |x| ≤ wall lam → |defect hl (bohrWardTraceMode lam m) x| ≤
        C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m * (max 0 (|x| - bohrRawRadius lam)) ^ 2) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := radius_pos hl
  let B : ℝ := wall lam / a + 1
  have hB : 1 ≤ B := by dsimp only [B]; linarith [div_pos (wall_pos hl) ha]
  have hR : wallChebBase lam = 4 * B := rfl
  obtain ⟨CL, hCL, hLift⟩ := lift_traceMode_c3_bounds hl
  have hV_reg : ContDiff ℝ 4 (potential lam) := regular hl
  have hK : IsCompact (Icc (-wall lam) (wall lam)) := isCompact_Icc
  obtain ⟨MV1, hMV1⟩ := hK.exists_bound_of_continuousOn (hV_reg.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨MV2, hMV2⟩ := hK.exists_bound_of_continuousOn
    ((hV_reg.of_le (by norm_num) : ContDiff ℝ 2 (potential lam)).continuous_iteratedDeriv 2 le_rfl).continuousOn
  obtain ⟨MV3, hMV3⟩ := hK.exists_bound_of_continuousOn
    ((hV_reg.of_le (by norm_num) : ContDiff ℝ 3 (potential lam)).continuous_iteratedDeriv 3 le_rfl).continuousOn
  let MV := max (max (max MV1 MV2) MV3) 0 + 1
  have hMV : 0 < MV := by positivity
  let Ka := max 1 (a⁻¹)
  have hKa : 1 ≤ Ka := le_max_left _ _
  let C : ℝ := 16 * (CL + 1) * (MV + 1) * (4 * B) * Ka ^ 2
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun m => ?_⟩
  have hpow_ge : 1 ≤ wallChebBase lam ^ m := one_le_pow₀ (wallChebBase_gt_one hl).le
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hf_bds : ∀ x, |x| ≤ wall lam →
      |bohrWardTraceMode lam m x| ≤ (4 * B) * wallChebBase lam ^ m ∧
      |deriv (bohrWardTraceMode lam m) x| ≤ 2 * Ka * (4 * B) * ((m : ℝ) + 1) * wallChebBase lam ^ m ∧
      |deriv (deriv (bohrWardTraceMode lam m)) x| ≤ 4 * Ka ^ 2 * (4 * B) * ((m : ℝ) + 1) ^ 2 * wallChebBase lam ^ m := by
    intro x hx
    have hxt : |x / a| ≤ B := by
      rw [abs_div, abs_of_pos ha]
      have : |x| / a ≤ wall lam / a := div_le_div_of_nonneg_right hx ha.le
      dsimp only [B]; linarith
    have hT := chebT_deriv_bounds hB (m + 1) (x / a) hxt
    have h1 : |bohrWardTraceMode lam m x| ≤ (4 * B) * wallChebBase lam ^ m := by
      unfold bohrWardTraceMode
      have hcast : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, hR]
      exact hT.1.trans_eq (by rw [pow_succ]; ring)
    have hd1 : deriv (bohrWardTraceMode lam m) = fun z => a⁻¹ * (T ℝ ((m + 1 : ℕ) : ℤ)).derivative.eval (z / a) := by
      funext z; unfold bohrWardTraceMode
      have hcast : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast]
      have h := (((T ℝ ((m + 1 : ℕ) : ℤ)).hasDerivAt (z / a)).comp z ((hasDerivAt_id z).div_const a))
      have hd := h.deriv
      dsimp only [Function.comp_def, id_eq] at hd
      rw [hd]; ring
    have hd2 : deriv (deriv (bohrWardTraceMode lam m)) =
        fun z => a⁻¹ ^ 2 * (T ℝ ((m + 1 : ℕ) : ℤ)).derivative.derivative.eval (z / a) := by
      rw [hd1]; funext z
      have h := ((((T ℝ ((m + 1 : ℕ) : ℤ)).derivative.hasDerivAt (z / a)).comp z ((hasDerivAt_id z).div_const a)).const_mul a⁻¹)
      have hd := h.deriv
      dsimp only [Function.comp_def, id_eq] at hd
      rw [hd]; ring
    refine ⟨h1, ?_, ?_⟩
    · rw [hd1, abs_mul, abs_of_pos (inv_pos.mpr ha), hR]
      have hka : a⁻¹ ≤ Ka := le_max_right _ _
      have hm2 : ((m + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by push_cast; linarith
      calc a⁻¹ * |(T ℝ ((m + 1 : ℕ) : ℤ)).derivative.eval (x / a)|
          ≤ Ka * ((((m + 1 : ℕ) : ℝ) + 1) * (4 * B) ^ (m + 1)) :=
            mul_le_mul hka hT.2.1 (abs_nonneg _) (by positivity)
        _ ≤ Ka * (2 * ((m : ℝ) + 1) * ((4 * B) * (4 * B) ^ m)) := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 (by positivity)) (by positivity)
        _ = 2 * Ka * (4 * B) * ((m : ℝ) + 1) * (4 * B) ^ m := by ring
    · rw [hd2, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ha) 2), hR]
      have hka : a⁻¹ ^ 2 ≤ Ka ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr ha.le) (le_max_right _ _) 2
      have hm2 : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 := by
        have hm2' : ((m + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by push_cast; linarith
        calc (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (2 * ((m : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hm2' 2
          _ = 4 * ((m : ℝ) + 1) ^ 2 := by ring
      calc a⁻¹ ^ 2 * |(T ℝ ((m + 1 : ℕ) : ℤ)).derivative.derivative.eval (x / a)|
          ≤ Ka ^ 2 * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (4 * B) ^ (m + 1)) :=
            mul_le_mul hka hT.2.2.1 (abs_nonneg _) (by positivity)
        _ ≤ Ka ^ 2 * (4 * ((m : ℝ) + 1) ^ 2 * (4 * B) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hm2 (show (0 : ℝ) ≤ (4 * B) ^ (m + 1) by positivity)) (by positivity)
        _ = 4 * Ka ^ 2 * (4 * B) * ((m : ℝ) + 1) ^ 2 * (4 * B) ^ m := by rw [pow_succ]; ring
  have h4B_ge : (1 : ℝ) ≤ 4 * B := by linarith
  have hKa2_ge : (1 : ℝ) ≤ Ka ^ 2 := one_le_pow₀ hKa
  have hCL1_ge : (1 : ℝ) ≤ CL + 1 := by linarith
  have hMV1_ge : (1 : ℝ) ≤ MV + 1 := by linarith
  have hKa_le_Ka2 : Ka ≤ Ka ^ 2 := by
    have : Ka ^ 1 ≤ Ka ^ 2 := pow_le_pow_right₀ hKa (by decide)
    simpa using this
  have hCgeCL : CL ≤ C := by
    dsimp only [C]
    have h1 : (1 : ℝ) ≤ (MV + 1) * (4 * B) * Ka ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMV1_ge h4B_ge) hKa2_ge
    calc CL ≤ 16 * (CL + 1) * 1 := by linarith
      _ ≤ 16 * (CL + 1) * ((MV + 1) * (4 * B) * Ka ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hCge_4BKa2 : 4 * (4 * B) * Ka ^ 2 ≤ C := by
    dsimp only [C]
    have h1 : (1 : ℝ) ≤ (CL + 1) * (MV + 1) := one_le_mul_of_one_le_of_one_le hCL1_ge hMV1_ge
    calc 4 * (4 * B) * Ka ^ 2 ≤ 16 * 1 * ((4 * B) * Ka ^ 2) := by
            have : (0 : ℝ) ≤ (4 * B) * Ka ^ 2 := by positivity
            linarith
      _ ≤ 16 * ((CL + 1) * (MV + 1)) * ((4 * B) * Ka ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = _ := by ring
  have hclip_le : bohrWardModeClipPrice lam m ≤ C * ((m : ℝ) + 1) ^ 2 * wallChebBase lam ^ m := by
    change 1 + sSup ((fun z => |deriv (bohrWardTraceMode lam m) z|) '' Icc (-wall lam) (wall lam)) ≤ _
    have hsup : sSup ((fun z => |deriv (bohrWardTraceMode lam m) z|) '' Icc (-wall lam) (wall lam)) ≤
        2 * Ka * (4 * B) * ((m : ℝ) + 1) * wallChebBase lam ^ m := by
      refine csSup_le ⟨|deriv (bohrWardTraceMode lam m) 0|, 0, ⟨by linarith [wall_pos hl], (wall_pos hl).le⟩, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (hf_bds z (abs_le.mpr hz)).2.1
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 * wallChebBase lam ^ m :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hpow_ge
    have h2 : ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ 2 := by
      have : ((m : ℝ) + 1) ^ 1 ≤ ((m : ℝ) + 1) ^ 2 := pow_le_pow_right₀ hm1 (by decide)
      simpa using this
    have hCge : 1 + 2 * Ka * (4 * B) ≤ C := by
      have h1' : 1 ≤ (4 * B) * Ka ^ 2 := one_le_mul_of_one_le_of_one_le h4B_ge hKa2_ge
      have h2' : 2 * Ka * (4 * B) ≤ 2 * (4 * B) * Ka ^ 2 := by
        have := mul_le_mul_of_nonneg_right hKa_le_Ka2 (by positivity : (0 : ℝ) ≤ 2 * (4 * B))
        linarith
      linarith
    calc 1 + sSup ((fun z => |deriv (bohrWardTraceMode lam m) z|) '' Icc (-wall lam) (wall lam))
        ≤ 1 * (((m : ℝ) + 1) ^ 2 * wallChebBase lam ^ m) +
            (2 * Ka * (4 * B)) * (((m : ℝ) + 1) ^ 2 * wallChebBase lam ^ m) := by
          refine add_le_add (by linarith) (hsup.trans ?_)
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Ka * (4 * B)))
            (pow_nonneg (zero_le_one.trans (wallChebBase_gt_one hl).le) m)
          linarith
      _ = (1 + 2 * Ka * (4 * B)) * (((m : ℝ) + 1) ^ 2 * wallChebBase lam ^ m) := by ring
      _ ≤ C * (((m : ℝ) + 1) ^ 2 * wallChebBase lam ^ m) :=
          mul_le_mul_of_nonneg_right hCge (by positivity)
      _ = _ := by ring
  have hfm4 : ContDiff ℝ 4 (bohrWardTraceMode lam m) := by
    let P := T ℝ ((m : ℤ) + 1)
    have he : ContDiff ℝ 4 (fun x : ℝ => P.eval x) := by
      simpa only [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) 4
    exact he.comp (contDiff_id.div_const a)
  have hv3 : ContDiff ℝ 3 (lift lam (bohrWardTraceMode lam m)) := lift_reg hl hfm4
  have hsq_chord : square (wall lam) (C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m)
      (chord (lift lam (bohrWardTraceMode lam m))) :=
    square_chord_of_deriv3_le (by positivity) hv3 fun x hx =>
      (hLift m x hx).2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCgeCL (by positivity)) (by positivity))
  -- Second derivative bound on `defect hl (bohrWardTraceMode lam m)` on `[-wall, wall]`:
  have hdef_bds : ∀ x, |x| ≤ wall lam → |defect hl (bohrWardTraceMode lam m) x| ≤
      C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m * (max 0 (|x| - bohrRawRadius lam)) ^ 2 := by
    let v := lift lam (bohrWardTraceMode lam m)
    have hmarg2 : ContDiff ℝ 2 (marginal hl v) := by
      have hdv : ContDiff ℝ 2 (deriv v) := (show ContDiff ℝ (2 + 1) v by simpa using hv3).deriv'
      simpa only [mean, one_mul, marginal, chord, Nat.cast_ofNat] using
        averaged_smooth (n := 2) (on_q hl) (p := fun _ => 1) continuous_const hdv
    have hxi2 : ContDiff ℝ 2 (xi hl (potential lam) v) := by
      have hdV : ContDiff ℝ 2 (deriv (potential lam)) :=
        (show ContDiff ℝ (2 + 1) (potential lam) by simpa using hV_reg.of_le (by norm_num)).deriv'
      exact (hdV.mul (hv3.of_le (by norm_num))).sub (contDiff_const.mul hmarg2)
    have hdef2 : ContDiff ℝ 2 (defect hl (bohrWardTraceMode lam m)) :=
      hxi2.sub ((hfm4.of_le (by norm_num)).sub contDiff_const)
    -- Bound `|deriv (deriv (marginal hl v)) x| ≤ CL * (m+1)^3 * R_w^m`:
    have hmarg_d2 : ∀ x, |x| ≤ wall lam → |deriv (deriv (marginal hl v)) x| ≤
        CL * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m := fun x hx => by
      have hdv2 : ContDiff ℝ 2 (deriv v) := (show ContDiff ℝ (2 + 1) v by simpa using hv3).deriv'
      have hdv1 : ContDiff ℝ 1 (deriv (deriv v)) := (show ContDiff ℝ (1 + 1) (deriv v) by simpa using hdv2).deriv'
      have h1 : deriv (marginal hl v) = fun z => ∫ y, mean (fun t => 1 * (1 - t)) (deriv (deriv v)) z y ∂(qLaw hl : Measure ℝ) := by
        funext z
        have hd := (on_q hl).diff (mean_cont continuous_const hdv2.continuous)
          (mean_cont (p := fun t => 1 * (1 - t)) (by fun_prop) (hdv2.continuous_deriv (by norm_num)))
          (mean_diff continuous_const (hdv2.of_le (by norm_num))) z
        simpa only [marginal, chord, mean, one_mul] using hd.deriv
      have h2 : deriv (deriv (marginal hl v)) x =
          ∫ y, mean (fun t => (1 * (1 - t)) * (1 - t)) (deriv (deriv (deriv v))) x y ∂(qLaw hl : Measure ℝ) := by
        rw [h1]
        have hd := (on_q hl).diff
          (mean_cont (p := fun t => 1 * (1 - t)) (by fun_prop) hdv1.continuous)
          (mean_cont (p := fun t => (1 * (1 - t)) * (1 - t)) (by fun_prop) (hdv1.continuous_deriv le_rfl))
          (mean_diff (p := fun t => 1 * (1 - t)) (by fun_prop) hdv1) x
        exact hd.deriv
      rw [h2, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := CL * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m) ?_).trans_eq
        (by rw [probReal_univ, mul_one])
      filter_upwards [q_band hl] with y hy
      have hyw : |y| ≤ wall lam := (abs_le.mpr hy).trans (band_inside hl).le
      unfold mean
      refine (norm_integral_le_of_norm_le_const (C := CL * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m) ?_).trans_eq
        (by rw [probReal_univ, mul_one])
      filter_upwards [show ∀ᵐ t ∂seg, t ∈ Ioc (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      have hpt : |(1 * (1 - t)) * (1 - t)| ≤ 1 := by
        rw [one_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.2))]
        nlinarith [ht.1, ht.2]
      exact (mul_le_of_le_one_left (abs_nonneg _) hpt).trans ((hLift m _ (line_mem hx hyw ht)).2.2.2)
    -- Bound `|deriv (deriv (defect ...)) x|`:
    have hdef_d2 : ∀ x, |x| ≤ wall lam → |deriv (deriv (defect hl (bohrWardTraceMode lam m))) x| ≤
        C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m := fun x hx => by
      have hdV2 : ContDiff ℝ 2 (deriv (potential lam)) :=
        (show ContDiff ℝ (2 + 1) (potential lam) by simpa using hV_reg.of_le (by norm_num)).deriv'
      have hdV1 : ContDiff ℝ 1 (deriv (deriv (potential lam))) :=
        (show ContDiff ℝ (1 + 1) (deriv (potential lam)) by simpa using hdV2).deriv'
      have hv2 : ContDiff ℝ 2 v := hv3.of_le (by norm_num)
      have hv1' : ContDiff ℝ 1 (deriv v) := (show ContDiff ℝ (1 + 1) v by simpa using hv2).deriv'
      have hdrift_d1 : deriv (drift (potential lam) v) =
          fun z => deriv (deriv (potential lam)) z * v z + deriv (potential lam) z * deriv v z := by
        funext z; unfold drift
        exact (((hdV2.differentiable (by norm_num) z).hasDerivAt).mul
          ((hv2.differentiable (by norm_num) z).hasDerivAt)).deriv
      have hdrift_d2 : deriv (deriv (drift (potential lam) v)) x =
          deriv (deriv (deriv (potential lam))) x * v x +
          2 * deriv (deriv (potential lam)) x * deriv v x +
          deriv (potential lam) x * deriv (deriv v) x := by
        rw [hdrift_d1]
        have h1 := ((hdV1.differentiable one_ne_zero x).hasDerivAt).mul ((hv2.differentiable (by norm_num) x).hasDerivAt)
        have h2 := ((hdV2.differentiable (by norm_num) x).hasDerivAt).mul ((hv1'.differentiable one_ne_zero x).hasDerivAt)
        have hd := (h1.add h2).deriv
        change deriv (deriv (deriv (potential lam)) * v + deriv (potential lam) * deriv v) x = _
        rw [hd]; ring
      have hdef_d1 : deriv (defect hl (bohrWardTraceMode lam m)) =
          fun z => deriv (drift (potential lam) v) z - 2 * deriv (marginal hl v) z -
            deriv (bohrWardTraceMode lam m) z := by
        funext z; unfold defect xi
        have h1 : HasDerivAt (drift (potential lam) v) (deriv (drift (potential lam) v) z) z :=
          ((hdV2.mul hv2).differentiable (by norm_num) z).hasDerivAt
        have h2 : HasDerivAt (fun y => 2 * marginal hl v y) (2 * deriv (marginal hl v) z) z :=
          (hmarg2.differentiable (by norm_num) z).hasDerivAt.const_mul 2
        have h3 : HasDerivAt (fun y => bohrWardTraceMode lam m y - edgeMean lam (bohrWardTraceMode lam m))
            (deriv (bohrWardTraceMode lam m) z - 0) z :=
          ((hfm4.differentiable (by norm_num) z).hasDerivAt).fun_sub
            (hasDerivAt_const z (edgeMean lam (bohrWardTraceMode lam m)))
        rw [((h1.fun_sub h2).fun_sub h3).deriv]; ring
      have hdef_d2_eq : deriv (deriv (defect hl (bohrWardTraceMode lam m))) x =
          deriv (deriv (drift (potential lam) v)) x - 2 * deriv (deriv (marginal hl v)) x -
            deriv (deriv (bohrWardTraceMode lam m)) x := by
        rw [hdef_d1]
        have h1 : ContDiff ℝ 1 (deriv (drift (potential lam) v)) :=
          (show ContDiff ℝ (1 + 1) (drift (potential lam) v) by simpa using hdV2.mul hv2).deriv'
        have h2 : ContDiff ℝ 1 (deriv (marginal hl v)) :=
          (show ContDiff ℝ (1 + 1) (marginal hl v) by simpa using hmarg2).deriv'
        have h3 : ContDiff ℝ 1 (deriv (bohrWardTraceMode lam m)) :=
          (show ContDiff ℝ (1 + 1) (bohrWardTraceMode lam m) by simpa using hfm4.of_le (by norm_num)).deriv'
        exact (((h1.differentiable one_ne_zero x).hasDerivAt.sub
          ((h2.differentiable one_ne_zero x).hasDerivAt.const_mul 2)).sub
          (h3.differentiable one_ne_zero x).hasDerivAt).deriv
      rw [hdef_d2_eq, hdrift_d2]
      have hV1x : |deriv (potential lam) x| ≤ MV :=
        (hMV1 x (abs_le.mp hx)).trans (by dsimp only [MV]; linarith [le_max_left MV1 MV2, le_max_left (max MV1 MV2) MV3, le_max_left (max (max MV1 MV2) MV3) 0])
      have hV2x : |deriv (deriv (potential lam)) x| ≤ MV := by
        have h := hMV2 x (abs_le.mp hx); rw [iteratedDeriv_succ, iteratedDeriv_one] at h
        exact h.trans (by dsimp only [MV]; linarith [le_max_right MV1 MV2, le_max_left (max MV1 MV2) MV3, le_max_left (max (max MV1 MV2) MV3) 0])
      have hV3x : |deriv (deriv (deriv (potential lam))) x| ≤ MV := by
        have h := hMV3 x (abs_le.mp hx); rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h
        exact h.trans (by dsimp only [MV]; linarith [le_max_right (max MV1 MV2) MV3, le_max_left (max (max MV1 MV2) MV3) 0])
      have hL := hLift m x hx
      have hM_d2 := hmarg_d2 x hx
      have hF_d2 := (hf_bds x hx).2.2
      have htri : |deriv (deriv (deriv (potential lam))) x * v x + 2 * deriv (deriv (potential lam)) x * deriv v x +
            deriv (potential lam) x * deriv (deriv v) x - 2 * deriv (deriv (marginal hl v)) x -
            deriv (deriv (bohrWardTraceMode lam m)) x| ≤
          |deriv (deriv (deriv (potential lam))) x| * |v x| + 2 * |deriv (deriv (potential lam)) x| * |deriv v x| +
            |deriv (potential lam) x| * |deriv (deriv v) x| + 2 * |deriv (deriv (marginal hl v)) x| +
            |deriv (deriv (bohrWardTraceMode lam m)) x| := by
        refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb1 := mul_le_mul hV3x hL.1 (abs_nonneg _) hMV.le
      have hb2 := mul_le_mul hV2x hL.2.1 (abs_nonneg _) hMV.le
      have hb3 := mul_le_mul hV1x hL.2.2.1 (abs_nonneg _) hMV.le
      have hm23 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hm1 (by decide)
      have hC_big : 4 * MV * CL + 2 * CL + 4 * Ka ^ 2 * (4 * B) ≤ C := by
        dsimp only [C]
        have h1 : (1 : ℝ) ≤ (4 * B) * Ka ^ 2 := one_le_mul_of_one_le_of_one_le h4B_ge hKa2_ge
        have h2 : (1 : ℝ) ≤ (CL + 1) * (MV + 1) := one_le_mul_of_one_le_of_one_le hCL1_ge hMV1_ge
        have h3 : 4 * MV * CL + 2 * CL ≤ 6 * ((CL + 1) * (MV + 1)) := by
          have : 0 ≤ MV := hMV.le; have : 0 ≤ CL := hCL.le; nlinarith
        have h3' : 6 * ((CL + 1) * (MV + 1)) ≤ 6 * ((CL + 1) * (MV + 1)) * ((4 * B) * Ka ^ 2) :=
          le_mul_of_one_le_right (by positivity) h1
        have h4 : 4 * Ka ^ 2 * (4 * B) ≤ 4 * ((CL + 1) * (MV + 1)) * ((4 * B) * Ka ^ 2) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4))
            (by positivity : (0 : ℝ) ≤ (4 * B) * Ka ^ 2)
          linarith
        have hnn : 0 ≤ ((CL + 1) * (MV + 1)) * ((4 * B) * Ka ^ 2) := by positivity
        linarith
      have hF_d2' : |deriv (deriv (bohrWardTraceMode lam m)) x| ≤
          4 * Ka ^ 2 * (4 * B) * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m :=
        hF_d2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm23 (by positivity : (0 : ℝ) ≤ 4 * Ka ^ 2 * (4 * B)))
          (pow_nonneg (zero_le_one.trans (wallChebBase_gt_one hl).le) m))
      calc _ ≤ (4 * MV * CL + 2 * CL + 4 * Ka ^ 2 * (4 * B)) * (((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m) := by
              linarith [htri, hb1, hb2, hb3, hM_d2, hF_d2']
        _ ≤ C * (((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m) := mul_le_mul_of_nonneg_right hC_big (by positivity)
        _ = _ := by ring
    intro x hx
    exact abs_le_sq_of_eq_zero_on_Icc ha (band_inside hl).le (by positivity) hdef2
      (fun z hz => solves hl bey hfm4 (abs_le.mp hz)) hdef_d2 hx
  refine ⟨hclip_le, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    hsq_chord, hdef_bds⟩
  · exact (hf_bds x hx).1.trans (mul_le_mul_of_nonneg_right (by
      have := mul_le_mul_of_nonneg_left hKa2_ge (by positivity : (0 : ℝ) ≤ 4 * B); linarith) (by positivity))
  · exact (hf_bds x hx).2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by
        have := mul_le_mul_of_nonneg_right hKa_le_Ka2 (by positivity : (0 : ℝ) ≤ 2 * (4 * B)); linarith) (by positivity)) (by positivity))
  · exact (hf_bds x hx).2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
  · exact (hLift m x hx).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCgeCL (by positivity)) (by positivity))
  · exact (hLift m x hx).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCgeCL (by positivity)) (by positivity))

end GrowthBounds

/-! ### Section 4: Parametric `δ`-Rigidity, No-Op Clipping, Actual Covariance Convergence & Exact Whitening -/

section ActualCovarianceAndWhitening

/-- Parametric rank-rigidity radius `D^{-2/3 + δ} * rankNumber(i)^{-1/3}`. -/
def radiusParam (δ : ℝ) {D : ℕ} (i : Fin D) : ℝ :=
  (D : ℝ) ^ (-(2 / 3 : ℝ) + δ) * (rankNumber i : ℝ) ^ (-(1 / 3 : ℝ))

def rareParam {lam : ℝ} (hl : 0 < lam) (δ : ℝ) (D : ℕ) : Set (Fin D → ℝ) :=
  {X : Fin D → ℝ | ∃ i, radiusParam δ i < |X i - classicalLocation hl i|}

theorem measurable_rareParam {lam : ℝ} (hl : 0 < lam) (δ : ℝ) (D : ℕ) :
    MeasurableSet (rareParam hl δ D) := by
  simp only [rareParam, setOf_exists]
  exact MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (by fun_prop)

theorem radiusParam_le {D : ℕ} (δ : ℝ) (i : Fin D) :
    radiusParam δ i ≤ (D : ℝ) ^ (-(2 / 3 : ℝ) + δ) :=
  mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (rank_one i) (by norm_num))

/-- Pointwise `distance2` bound on `(rareParam hl δ D)ᶜ`: `distance2 hl X ≤ 6 * D^{-2 + 2 δ}`. -/
theorem distance2_good_param {lam : ℝ} (hl : 0 < lam) {δ : ℝ} {D : ℕ} (hD : 0 < D)
    {X : Fin D → ℝ} (hx : X ∉ rareParam hl δ D) :
    distance2 hl X ≤ 6 * (D : ℝ) ^ (-2 + 2 * δ) := by
  have hp : 0 < (D : ℝ) := by positivity
  have hsq : ∀ i : Fin D, radiusParam δ i ^ 2 = (D : ℝ) ^ (-(4 / 3 : ℝ) + 2 * δ) * weight (rankNumber i) := fun i => by
    rw [radiusParam, mul_pow, ← rpow_mul_natCast (Nat.cast_nonneg _), ← rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    · congr 1; ring
    · unfold weight; congr 1; norm_num
  have h (i : Fin D) : |X i - classicalLocation hl i| ^ 2 ≤
      (D : ℝ) ^ (-(4 / 3 : ℝ) + 2 * δ) * weight (rankNumber i) := by
    rw [← hsq i]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt fun hlt => hx ⟨i, hlt⟩) 2
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum] at hs
  refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (ranked D)
    (by positivity))) (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [cube, show (-2 + 2 * δ : ℝ) = -1 + (-(4 / 3 : ℝ) + 2 * δ) + 1 / 3 by ring,
    rpow_add hp, rpow_add hp, rpow_add hp, rpow_add hp, rpow_neg_one]
  ring

/-- Pointwise `cost` bound on `(rareParam hl δ D)ᶜ`: `cost hl X ≤ √(12 + 8 a²) * D^{-1 + δ}` for `δ ≥ 0`. -/
theorem cost_good_param {lam : ℝ} (hl : 0 < lam) {δ : ℝ} (hδ : 0 ≤ δ) {D : ℕ} (hD : 0 < D)
    {X : Fin D → ℝ} (hx : X ∉ rareParam hl δ D) :
    cost hl X ≤ Real.sqrt (12 + 8 * bohrRawRadius lam ^ 2) * (D : ℝ) ^ (-1 + δ) := by
  have hp : 0 < (D : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hd2 := distance2_good_param hl hD hx
  have hinv2 : ((D : ℝ)⁻¹) ^ 2 ≤ (D : ℝ) ^ (-2 + 2 * δ) := by
    rw [← rpow_neg_one, ← rpow_mul_natCast hp.le]
    exact rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
  have hcr := cost_rank hl hD X
  have hsq : cost hl X ^ 2 ≤ (12 + 8 * bohrRawRadius lam ^ 2) * (D : ℝ) ^ (-2 + 2 * δ) := by
    have hnn : 0 ≤ 8 * bohrRawRadius lam ^ 2 := by positivity
    nlinarith
  have hsr : (Real.sqrt (12 + 8 * bohrRawRadius lam ^ 2) * (D : ℝ) ^ (-1 + δ)) ^ 2 =
      (12 + 8 * bohrRawRadius lam ^ 2) * (D : ℝ) ^ (-2 + 2 * δ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← rpow_mul_natCast hp.le]
    congr 2; ring
  exact (sq_le_sq₀ (positive_cost hl) (by positivity)).mp (hsq.trans_eq hsr.symm)

/-- Parametric `δ`-rigidity tail from `BeyTheorem24` for ANY `0 < δ < 1/2`. -/
theorem ranked_tail_param (bey : BeyTheorem24) {lam : ℝ} (hlam : 0 < lam) {δ : ℝ}
    (hδ0 : 0 < δ) (hδlt : δ < 1 / 2) (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n)
    (hDlim : Tendsto D atTop atTop) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (law lam (D n)).real (rareParam hlam δ (D n)) ≤ 2 * ((D n : ℝ) * Real.exp (-(D n : ℝ) ^ c)) := by
  let q := canonicalHeatQ lam
  let b := bohrRawWallScale q * bohrRawWallFactor q
  let a := bohrRawRadius lam
  obtain ⟨c, hc, _, _, M, hM, hfin, hmin⟩ := BohrBeyEquilibrium.selected_unique_equilibrium hlam
  let V := bohrC4GlobalPotential q c
  have hreg := raw_regular hlam hc hM hfin hmin
  have hγ (d : ℕ) (i : Fin d) : classicalLocation hlam i ∈ Icc (-a) a ∧
      (BohrBeyEquilibrium.qLaw hlam : Measure ℝ).real (Iic (classicalLocation hlam i)) =
        (i.val + 1 : ℝ) / d := ⟨abs_le.mp (raw_locations hlam i).1,
          BohrBeyEquilibrium.qLaw_classical_rank hlam i⟩
  obtain ⟨cRig, hcRig, N₀, hN₀⟩ := bey 2 (by norm_num) V _ _ _ _ hreg _ hγ δ hδ0
  let σ (n : ℕ) := bohrGlobalRawLaw (D n) V
  have hz (n : ℕ) := selected_global_raw_partition (Nat.zero_lt_two.trans_le (hD n)) hlam hc
  haveI (n : ℕ) : IsProbabilityMeasure (σ n) := bohr_global_raw_probability _ _ (hz n).1 (hz n).2
  haveI (n : ℕ) : IsProbabilityMeasure (law lam (D n)) := probability hlam (hD n)
  let B (n : ℕ) := bohrRawWall (D n) (-b) b
  have hB (n : ℕ) : MeasurableSet (B n) := bohr_raw_wall_measurable _ _ _
  have hCond (n : ℕ) : law lam (D n) = ProbabilityTheory.cond (σ n) (B n) :=
    (bohr_global_raw_condition_on_wall (D n) V (bohrRawPotential q) (-b) b
      (bohr_c4_global_potential_properties hlam hc).2.2.1 (hz n).1 (hz n).2).symm
  have hdlim : Tendsto (fun n => (D n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hDlim
  have htail : Tendsto (fun n => (D n : ℝ) * Real.exp (-(D n : ℝ) ^ cRig)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using ward_rank_exponential_tail_tendsto hcRig 1 hDlim
  have hbad : ∀ᶠ n in atTop, (σ n).real (rareParam hlam δ (D n)) ≤ (D n : ℝ) * Real.exp (-(D n : ℝ) ^ cRig) := by
    filter_upwards [hDlim.eventually_ge_atTop N₀] with n hn
    let slots (i : Fin (D n)) : Set (Fin (D n) → ℝ) := {s | radiusParam δ i < |s i - classicalLocation hlam i|}
    have hslot (i : Fin (D n)) : (σ n).real (slots i) ≤ Real.exp (-(D n : ℝ) ^ cRig) := by
      have h := hN₀ (D n) hn i
      have hLaw : orderedGibbsLaw 2 V (D n) = σ n := BohrBeyOrdered.eq22_law (Nat.zero_lt_of_lt i.isLt) V
      rw [hLaw] at h
      simpa [slots, radiusParam, rankNumber] using h
    have he : rareParam hlam δ (D n) = ⋃ i, slots i := by ext s; simp [rareParam, slots]
    calc (σ n).real (rareParam hlam δ (D n))
        = (σ n).real (⋃ i, slots i) := by rw [he]
      _ ≤ ∑ i, (σ n).real (slots i) := measureReal_iUnion_fintype_le slots
      _ ≤ ∑ _ : Fin (D n), Real.exp (-(D n : ℝ) ^ cRig) := Finset.sum_le_sum fun i _ => hslot i
      _ = _ := by simp
  have hmargin : 0 < b - a := sub_pos.mpr (bohr_raw_radius_lt_wall hlam).2.1
  have hexp_neg : 0 < 2 / 3 - δ := by linarith
  have hsmall : Tendsto (fun n => (D n : ℝ) ^ (-(2 / 3 : ℝ) + δ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hexp_neg).comp hdlim
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]; congr 1; ring
  have hwall : ∀ᶠ n in atTop, (B n)ᶜ ⊆ rareParam hlam δ (D n) := by
    filter_upwards [hsmall.eventually_lt_const hmargin] with n hn s hs
    have hnot : ¬ ∀ i, s i ∈ Icc (-b) b := hs
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    have hab : b < |s i| := lt_of_not_ge fun h => hi (abs_le.mp h)
    have ht : |s i| ≤ |s i - classicalLocation hlam i| + |classicalLocation hlam i| := by
      simpa only [sub_add_cancel] using abs_add_le (s i - classicalLocation hlam i) (classicalLocation hlam i)
    exact ⟨i, (radiusParam_le δ i).trans_lt (by linarith [(raw_locations hlam i).1])⟩
  refine ⟨cRig, hcRig, ?_⟩
  filter_upwards [hbad, hwall, htail.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hw ht
  have hhalf : (1 / 2 : ℝ) ≤ (σ n).real (B n) := by
    have hsum := probReal_add_probReal_compl (μ := σ n) (hB n)
    have hle := (measureReal_mono (μ := σ n) hw).trans (hn.trans ht)
    linarith
  have hinv : ((σ n).real (B n))⁻¹ ≤ 2 := by
    apply (inv_le_comm₀ (by linarith : 0 < (σ n).real (B n)) (by norm_num : (0 : ℝ) < 2)).mpr
    norm_num; exact hhalf
  rw [hCond, Measure.real, ProbabilityTheory.cond_apply (hB n), ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hsub : (σ n) (B n ∩ rareParam hlam δ (D n)) ≤ (σ n) (rareParam hlam δ (D n)) := measure_mono inter_subset_right
  calc ((σ n) (B n)).toReal⁻¹ * ((σ n) (B n ∩ rareParam hlam δ (D n))).toReal
      ≤ 2 * (σ n).real (rareParam hlam δ (D n)) :=
        mul_le_mul hinv (ENNReal.toReal_mono (measure_ne_top _ _) hsub) ENNReal.toReal_nonneg (by norm_num)
    _ ≤ 2 * ((D n : ℝ) * Real.exp (-(D n : ℝ) ^ cRig)) := mul_le_mul_of_nonneg_left hn (by norm_num)

/-- Actual recentered clipped scalar mode `U_m(X) = clipped lam m X - E[clipped lam m]`. -/
def centeredClippedMode (lam : ℝ) (D m : ℕ) (X : Fin D → ℝ) : ℝ :=
  clipped lam m X - ∫ Y, clipped lam m Y ∂law lam D

/-- Actual finite-`D` clipped-mode covariance matrix `Σ_D(k, m) = E[U_k U_m]`. -/
def clippedModeCov (lam : ℝ) (D h : ℕ) : Matrix (Fin h) (Fin h) ℝ :=
  fun k m => ∫ X, centeredClippedMode lam D k.val X * centeredClippedMode lam D m.val X ∂law lam D

theorem centeredClippedMode_cont (lam : ℝ) (D m : ℕ) :
    Continuous (centeredClippedMode lam D m) :=
  (clip_cont m lam D).sub continuous_const

theorem centeredClippedMode_abs_le {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 2 ≤ D)
    (m : ℕ) (X : Fin D → ℝ) :
    |centeredClippedMode lam D m X| ≤ 2 * threshold lam D m := by
  haveI := probability hl hD
  have hmean : |∫ Y, clipped lam m Y ∂law lam D| ≤ threshold lam D m := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := threshold lam D m)
      (ae_of_all _ fun Y => by rw [Real.norm_eq_abs]; exact clip_bound hl m)).trans_eq
      (by rw [probReal_univ, mul_one])
  unfold centeredClippedMode
  exact (abs_sub _ _).trans (by linarith [clip_bound hl m (D := D) (X := X)])

theorem centeredClippedMode_mean_zero {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 2 ≤ D) (m : ℕ) :
    (∫ X, centeredClippedMode lam D m X ∂law lam D) = 0 := by
  haveI := probability hl hD
  unfold centeredClippedMode
  rw [integral_sub (wall_int hl hD (clip_cont m lam D)) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  exact _root_.sub_self _

private theorem modes_cont {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 2 ≤ D) (m : ℕ) :
    Continuous (fun X : Fin D → ℝ => modes lam X m) := by
  have heq : (fun X : Fin D → ℝ => modes lam X m) =
      fun X => traceGap hl X m - ∫ Y, traceGap hl Y m ∂law lam D :=
    funext fun X => gap_center hl m hD X
  rw [heq]
  exact (gap_cont hl m D).sub continuous_const

private theorem rare_eq_rareParam {lam : ℝ} (hl : 0 < lam) (D : ℕ) :
    rare hl D = rareParam hl (1 / 24) D := by
  ext Y
  simp only [rare, rareParam, radius, radiusParam, mem_setOf_eq]
  apply exists_congr; intro i
  rw [show (-5 / 8 : ℝ) = -(2 / 3 : ℝ) + 1 / 24 by norm_num]

theorem clippedModeCov_isHermitian (lam : ℝ) (D h : ℕ) :
    (clippedModeCov lam D h).IsHermitian := by
  ext k m
  simp only [Matrix.conjTranspose_apply, star_trivial, clippedModeCov]
  congr 1; funext X; ring

/-- Helper: `h_i = o(log D_i)` kills any exponential `R^{c * h_i}` against any negative power `D_i^{-α}`! -/
theorem sublog_exp_mul_rpow_tendsto_zero {D h : ℕ → ℕ} (hDlim : Tendsto D atTop atTop)
    (hsub : Tendsto (fun i => (h i : ℝ) / Real.log (D i : ℝ)) atTop (𝓝 0))
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) (p : ℕ) :
    Tendsto (fun i => (((h i : ℝ) + 1) ^ p) * R ^ (h i) * (D i : ℝ) ^ (-α)) atTop (𝓝 0) := by
  have hDR : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hDlim
  have hlogD : Tendsto (fun i => Real.log (D i : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hDR
  have hK : 0 ≤ Real.log R + (p : ℝ) := add_nonneg (Real.log_nonneg hR) (Nat.cast_nonneg p)
  have hrat : Tendsto (fun i => (Real.log R + (p : ℝ)) * ((h i : ℝ) / Real.log (D i : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using hsub.const_mul (Real.log R + (p : ℝ))
  have hexp_lim : Tendsto (fun i => Real.exp (-(α / 2) * Real.log (D i : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith : -(α / 2) < 0) hlogD)
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hexp_lim
  filter_upwards [hDR.eventually_gt_atTop 1, hlogD.eventually_gt_atTop 0,
    hrat.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < α / 2))] with i hD1 hlog0 hsm
  have hD0 : (0 : ℝ) < D i := by linarith
  have hR0 : 0 < R := by linarith
  have hpoly : ((h i : ℝ) + 1) ^ p ≤ Real.exp ((p : ℝ) * (h i : ℝ)) := by
    have h1 : (h i : ℝ) + 1 ≤ Real.exp (h i : ℝ) := by linarith [Real.add_one_le_exp (h i : ℝ)]
    calc ((h i : ℝ) + 1) ^ p ≤ (Real.exp (h i : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) h1 p
      _ = Real.exp ((p : ℝ) * (h i : ℝ)) := by rw [← Real.exp_nat_mul]
  have hpow : R ^ (h i) = Real.exp ((h i : ℝ) * Real.log R) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hR0]; ring_nf
  have hrp : (D i : ℝ) ^ (-α) = Real.exp (-α * Real.log (D i : ℝ)) := by
    rw [Real.rpow_def_of_pos hD0]; ring_nf
  rw [hpow, hrp]
  calc (((h i : ℝ) + 1) ^ p) * Real.exp ((h i : ℝ) * Real.log R) * Real.exp (-α * Real.log (D i : ℝ))
      ≤ Real.exp ((p : ℝ) * (h i : ℝ)) * Real.exp ((h i : ℝ) * Real.log R) * Real.exp (-α * Real.log (D i : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((Real.log R + (p : ℝ)) * (h i : ℝ) - α * Real.log (D i : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(α / 2) * Real.log (D i : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := (mul_le_mul_of_nonneg_right hsm hlog0.le)
        rw [mul_assoc, div_mul_cancel₀ _ hlog0.ne'] at hmul
        linarith

set_option maxHeartbeats 4000000 in
/-- **Key Entrywise Actual Clipped-Mode Covariance Convergence:**
on the literal `law lam D`, for `D ≥ D_0(lam)` independent of `k, m`:
`|Σ_D(k, m) - ((k+1)/4) δ_{k,m}| ≤ C_cov * ((k+1)(m+1))^5 * R_w^{k+m} * (D^{-5/24} + D^3 * Pr(rare))`! -/
theorem clippedModeCov_entry_error (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam) :
    ∃ C_cov : ℝ, 0 < C_cov ∧ ∀ᶠ D : ℕ in atTop,
      2 ≤ D ∧
      (∀ (X : Fin D → ℝ), order lam X → X ∉ rare hl D →
        ∀ m : ℕ, clipped lam m X = modes lam X m) ∧
      (∀ m : ℕ, |∫ X, traceGap hl X m ∂law lam D| ≤
        C_cov * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m *
          ((D : ℝ) ^ (-(1 / 4 : ℝ)) + (D : ℝ) * (law lam D).real (rare hl D))) ∧
      ∀ k m : ℕ,
        |(∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂law lam D) -
          (if k = m then ((k : ℝ) + 1) / 4 else 0)| ≤
        C_cov * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 5 * wallChebBase lam ^ (k + m) *
          ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * (law lam D).real (rare hl D)) := by
  obtain ⟨C, hC, hpkg⟩ := traceMode_growth_package bey hl
  have h1 := clip_budget hl bey
  let a := bohrRawRadius lam
  let K_cost := Real.sqrt (12 + 8 * a ^ 2)
  have hKcost : 0 < K_cost := Real.sqrt_pos.mpr (by positivity)
  have hR1 : 1 < wallChebBase lam := wallChebBase_gt_one hl
  have hRb0 : 0 ≤ wallChebBase lam := zero_le_one.trans hR1.le
  have hD16 : Tendsto (fun D : ℕ => (D : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
  let W := wall lam
  have hW : 0 < W := wall_pos hl
  have ha : 0 < a := radius_pos hl
  let C_cov : ℝ := 500 * (C + 1) ^ 2 * (K_cost + 1) ^ 3 * (W + 1) ^ 4 * (wallChebBase lam + 1) ^ 2
  refine ⟨C_cov, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hD16.eventually_ge_atTop (K_cost + 2),
    h1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with D hD2 hD16_big hbud
  haveI := probability hl hD2
  have hDpos : 0 < D := by omega
  have hDR : (0 : ℝ) < D := by positivity
  have hDR1 : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
  let μ := law lam D
  let E := rare hl D
  have hEm : MeasurableSet E := measurable_rare (D := D) hl
  have hPr_nn : 0 ≤ μ.real E := ENNReal.toReal_nonneg
  have hPr_le1 : μ.real E ≤ 1 := by
    simpa [Measure.real, measure_univ] using ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ E))
  -- Step 1: `secondCost hl D ≤ D^{-15/8}` and `firstCost hl D ≤ D^{-15/16}`
  have hsc_le : secondCost hl D ≤ (D : ℝ) ^ (-(15 / 8 : ℝ)) := by
    have hmul : (D : ℝ) ^ (15 / 8 : ℝ) * secondCost hl D ≤ 1 := hbud
    have hinv := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hDR.le (-(15 / 8 : ℝ)))
    rw [← mul_assoc, ← Real.rpow_add hDR] at hinv
    simpa using hinv
  have hfc_le : firstCost hl D ≤ (D : ℝ) ^ (-(15 / 16 : ℝ)) := by
    have hsq := (cost_variance hl hD2).trans (Real.sqrt_le_sqrt hsc_le)
    refine hsq.trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hDR.le]
    congr 1; norm_num
  -- Helper: good-event bound on `cost hl X` and `|X i| - a`
  have hcost_good : ∀ (X : Fin D → ℝ), X ∉ E →
      cost hl X ≤ K_cost * (D : ℝ) ^ (-(23 / 24 : ℝ)) := fun X hnr => by
    have hnr' : X ∉ rareParam hl (1 / 24) D := by rwa [← rare_eq_rareParam hl D]
    have h := cost_good_param hl (by norm_num : (0 : ℝ) ≤ 1 / 24) hDpos hnr'
    refine h.trans_eq ?_
    dsimp only [K_cost, a]
    congr 2; norm_num
  have hedge_good : ∀ (X : Fin D → ℝ), X ∉ E → ∀ i : Fin D,
      max 0 (|X i| - a) ≤ (D : ℝ) ^ (-(5 / 8 : ℝ)) := fun X hnr i => by
    refine max_le (by positivity) ?_
    have hnot : |X i - classicalLocation hl i| ≤ radius i :=
      le_of_not_gt fun hlt => hnr ⟨i, hlt⟩
    have hrad : radius i ≤ (D : ℝ) ^ (-(5 / 8 : ℝ)) := by
      unfold radius
      refine (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (rank_one i) (by norm_num))).trans_eq ?_
      congr 1; norm_num
    have htri : |X i| ≤ |X i - classicalLocation hl i| + |classicalLocation hl i| := by
      simpa only [sub_add_cancel] using abs_add_le (X i - classicalLocation hl i) (classicalLocation hl i)
    linarith [(raw_locations hl i).1]
  -- Step 2: Uniform bound on `|traceGap_m|` and `|D * delta (defect f_m)|`
  let M (m : ℕ) : ℝ := C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m
  have hM_pos : ∀ m, 0 < M m := fun m => by dsimp only [M]; positivity
  have hclip_le_M : ∀ m, bohrWardModeClipPrice lam m ≤ M m := fun m => by
    have h1 := (hpkg m).1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 3 := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC.le) (by positivity))
  have hgap_good : ∀ (X : Fin D → ℝ), order lam X → X ∉ E → ∀ m : ℕ,
      |traceGap hl X m| ≤ K_cost * bohrWardModeClipPrice lam m * (D : ℝ) ^ (1 / 24 : ℝ) := fun X hX hnr m => by
    have hcg := hcost_good X hnr
    have htr := transport hl hDpos (band_inside hl).le hX (trace_smooth m lam).continuous
      (clip_price_pos hl m).le (clip_lip m)
    rw [traceGap, abs_mul, abs_of_pos hDR]
    calc (D : ℝ) * |delta hl X (bohrWardTraceMode lam m)|
        ≤ (D : ℝ) * (bohrWardModeClipPrice lam m * cost hl X) := mul_le_mul_of_nonneg_left htr hDR.le
      _ ≤ (D : ℝ) * (bohrWardModeClipPrice lam m * (K_cost * (D : ℝ) ^ (-(23 / 24 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcg (clip_price_pos hl m).le) hDR.le
      _ = K_cost * bohrWardModeClipPrice lam m * ((D : ℝ) * (D : ℝ) ^ (-(23 / 24 : ℝ))) := by ring
      _ = K_cost * bohrWardModeClipPrice lam m * (D : ℝ) ^ (1 / 24 : ℝ) := by
          congr 1; conv_lhs => arg 1; rw [← Real.rpow_one (D : ℝ)]
          rw [← Real.rpow_add hDR]; congr 1; norm_num
  have hgap_all : ∀ (X : Fin D → ℝ), order lam X → ∀ m : ℕ,
      |traceGap hl X m| ≤ 2 * (D : ℝ) * M m := fun X hX m => by
    have hfb : ∀ x, |x| ≤ W → |bohrWardTraceMode lam m x| ≤ M m := fun x hx => by
      have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact ((hpkg m).2.1 x hx).trans (by
        dsimp only [M]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hC.le) (pow_nonneg hRb0 m)
        linarith)
    have hsamp : |sample X (bohrWardTraceMode lam m)| ≤ M m := by
      unfold sample
      rw [abs_mul, abs_inv, abs_of_pos hDR]
      have hsum : |∑ i : Fin D, bohrWardTraceMode lam m (X i)| ≤ (D : ℝ) * M m :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ => hfb (X i) (hX i)).trans_eq (by simp))
      calc (D : ℝ)⁻¹ * |∑ i : Fin D, bohrWardTraceMode lam m (X i)|
          ≤ (D : ℝ)⁻¹ * ((D : ℝ) * M m) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hDR.le)
        _ = M m := by field_simp [hDR.ne']
    have hint : |∫ x, bohrWardTraceMode lam m x ∂(qLaw hl : Measure ℝ)| ≤ M m := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := M m)
        ((q_band hl).mono fun x hx => by
          rw [Real.norm_eq_abs]; exact hfb x ((abs_le.mpr hx).trans (band_inside hl).le))).trans_eq
        (by rw [probReal_univ, mul_one])
    rw [traceGap, abs_mul, abs_of_pos hDR, delta]
    have hsub := (abs_sub _ _).trans (add_le_add hsamp hint)
    nlinarith
  have hmean_gap_rough : ∀ m : ℕ, |∫ X, traceGap hl X m ∂μ| ≤
      bohrWardModeClipPrice lam m * (D : ℝ) ^ (1 / 16 : ℝ) := fun m => by
    have hbi := bias_le hl hD2 (trace_smooth m lam).continuous (clip_price_pos hl m).le (clip_lip m)
    have heq : (∫ X, traceGap hl X m ∂μ) = (D : ℝ) * bias hl D (bohrWardTraceMode lam m) := by
      unfold traceGap bias; exact integral_const_mul _ _
    rw [heq, abs_mul, abs_of_pos hDR]
    calc (D : ℝ) * |bias hl D (bohrWardTraceMode lam m)|
        ≤ (D : ℝ) * (bohrWardModeClipPrice lam m * firstCost hl D) := mul_le_mul_of_nonneg_left hbi hDR.le
      _ ≤ (D : ℝ) * (bohrWardModeClipPrice lam m * (D : ℝ) ^ (-(15 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfc_le (clip_price_pos hl m).le) hDR.le
      _ = bohrWardModeClipPrice lam m * ((D : ℝ) * (D : ℝ) ^ (-(15 / 16 : ℝ))) := by ring
      _ = bohrWardModeClipPrice lam m * (D : ℝ) ^ (1 / 16 : ℝ) := by
          congr 1; conv_lhs => arg 1; rw [← Real.rpow_one (D : ℝ)]
          rw [← Real.rpow_add hDR]; congr 1; norm_num
  -- Step 3: Exact no-op clipping on `order lam X ∧ X ∉ E` for ALL `m : ℕ` simultaneously!
  have hnoop : ∀ (X : Fin D → ℝ), order lam X → X ∉ E →
      ∀ m : ℕ, clipped lam m X = modes lam X m := fun X hX hnr m => by
    have h1 := hgap_good X hX hnr m
    have h2 := hmean_gap_rough m
    have hD24_16 : (D : ℝ) ^ (1 / 24 : ℝ) ≤ (D : ℝ) ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hDR1 (by norm_num)
    have hmodes_le : |modes lam X m| ≤ (K_cost + 1) * bohrWardModeClipPrice lam m * (D : ℝ) ^ (1 / 16 : ℝ) := by
      rw [gap_center hl m hD2 X]
      have hcp := (clip_price_pos hl m).le
      have h1' : |traceGap hl X m| ≤ K_cost * bohrWardModeClipPrice lam m * (D : ℝ) ^ (1 / 16 : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_left hD24_16 (mul_nonneg hKcost.le hcp))
      exact (abs_sub _ _).trans (by linarith [h1', h2])
    have hth_ge : (K_cost + 1) * bohrWardModeClipPrice lam m * (D : ℝ) ^ (1 / 16 : ℝ) ≤ threshold lam D m := by
      unfold threshold
      have hm2 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hD18_eq : (D : ℝ) ^ (1 / 8 : ℝ) = (D : ℝ) ^ (1 / 16 : ℝ) * (D : ℝ) ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_add hDR]; congr 1; norm_num
      rw [hD18_eq]
      have hcp := (clip_price_pos hl m).le
      have hD16p : 0 ≤ (D : ℝ) ^ (1 / 16 : ℝ) := by positivity
      calc (K_cost + 1) * bohrWardModeClipPrice lam m * (D : ℝ) ^ (1 / 16 : ℝ)
          ≤ (D : ℝ) ^ (1 / 16 : ℝ) * bohrWardModeClipPrice lam m * (D : ℝ) ^ (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hD16_big]) hcp) hD16p
        _ = (D : ℝ) ^ (1 / 16 : ℝ) * (D : ℝ) ^ (1 / 16 : ℝ) * 1 * bohrWardModeClipPrice lam m := by ring
        _ ≤ (D : ℝ) ^ (1 / 16 : ℝ) * (D : ℝ) ^ (1 / 16 : ℝ) * ((m : ℝ) + 1) ^ 2 * bohrWardModeClipPrice lam m := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (by positivity)) hcp
    unfold clipped bohrScalarModeClip
    rw [min_eq_right (abs_le.mp (hmodes_le.trans hth_ge)).2,
      max_eq_right (abs_le.mp (hmodes_le.trans hth_ge)).1]
  -- Step 4: Exact decomposition of `D * delta (xi V v_m) = traceGap_m + D * delta (defect f_m)`
  -- and pointwise bounds on `D * delta (defect f_m)` (quadratic edge vanishing!)
  have hxi_decomp : ∀ (m : ℕ) (X : Fin D → ℝ),
      (D : ℝ) * delta hl X (xi hl (potential lam) (lift lam (bohrWardTraceMode lam m))) =
        traceGap hl X m + (D : ℝ) * delta hl X (defect hl (bohrWardTraceMode lam m)) := fun m X => by
    have hf4 := bohrWardTraceMode_contDiff4 lam m
    have hdef_c : Continuous (defect hl (bohrWardTraceMode lam m)) :=
      (defect_reg hl hf4).continuous
    have heq : xi hl (potential lam) (lift lam (bohrWardTraceMode lam m)) =
        fun x => (bohrWardTraceMode lam m x - edgeMean lam (bohrWardTraceMode lam m)) +
          defect hl (bohrWardTraceMode lam m) x := funext fun x => by unfold defect; ring
    rw [heq, delta_add hl X (hf4.continuous.sub continuous_const) hdef_c,
      delta_sub hl X hf4.continuous continuous_const, delta_const hl hDpos X _, sub_zero, mul_add, traceGap]
  have hdef_int0 : ∀ m : ℕ, (∫ x, defect hl (bohrWardTraceMode lam m) x ∂(qLaw hl : Measure ℝ)) = 0 := fun m => by
    refine integral_eq_zero_of_ae ((q_band hl).mono fun x hx => ?_)
    exact solves hl bey (bohrWardTraceMode_contDiff4 lam m) hx
  have hdef_good : ∀ (X : Fin D → ℝ), order lam X → X ∉ E → ∀ m : ℕ,
      |(D : ℝ) * delta hl X (defect hl (bohrWardTraceMode lam m))| ≤ M m * (D : ℝ) ^ (-(1 / 4 : ℝ)) := fun X hX hnr m => by
    rw [delta, hdef_int0 m, sub_zero, sample, ← mul_assoc, mul_inv_cancel₀ hDR.ne', one_mul]
    have hterm : ∀ i : Fin D, |defect hl (bohrWardTraceMode lam m) (X i)| ≤ M m * (D : ℝ) ^ (-(5 / 4 : ℝ)) := fun i => by
      have h1 := (hpkg m).2.2.2.2.2.2.2 (X i) (hX i)
      have h2 := hedge_good X hnr i
      have hsq : (max 0 (|X i| - a)) ^ 2 ≤ (D : ℝ) ^ (-(5 / 4 : ℝ)) := by
        calc (max 0 (|X i| - a)) ^ 2
            ≤ ((D : ℝ) ^ (-(5 / 8 : ℝ))) ^ 2 := pow_le_pow_left₀ (le_max_left _ _) h2 2
          _ = (D : ℝ) ^ (-(5 / 4 : ℝ)) := by
              rw [← Real.rpow_mul_natCast hDR.le]; congr 1; norm_num
      exact h1.trans (mul_le_mul_of_nonneg_left hsq (hM_pos m).le)
    calc |∑ i : Fin D, defect hl (bohrWardTraceMode lam m) (X i)|
        ≤ ∑ i : Fin D, |defect hl (bohrWardTraceMode lam m) (X i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin D, M m * (D : ℝ) ^ (-(5 / 4 : ℝ)) := Finset.sum_le_sum fun i _ => hterm i
      _ = M m * ((D : ℝ) * (D : ℝ) ^ (-(5 / 4 : ℝ))) := by simp; ring
      _ = M m * (D : ℝ) ^ (-(1 / 4 : ℝ)) := by
          congr 1; conv_lhs => arg 1; rw [← Real.rpow_one (D : ℝ)]
          rw [← Real.rpow_add hDR]; congr 1; norm_num
  have hdef_all : ∀ (X : Fin D → ℝ), order lam X → ∀ m : ℕ,
      |(D : ℝ) * delta hl X (defect hl (bohrWardTraceMode lam m))| ≤ M m * W ^ 2 * (D : ℝ) := fun X hX m => by
    rw [delta, hdef_int0 m, sub_zero, sample, ← mul_assoc, mul_inv_cancel₀ hDR.ne', one_mul]
    have hterm : ∀ i : Fin D, |defect hl (bohrWardTraceMode lam m) (X i)| ≤ M m * W ^ 2 := fun i => by
      have h1 := (hpkg m).2.2.2.2.2.2.2 (X i) (hX i)
      have hm : max 0 (|X i| - a) ≤ W := max_le hW.le (by linarith [hX i])
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hm 2) (hM_pos m).le)
    calc |∑ i : Fin D, defect hl (bohrWardTraceMode lam m) (X i)|
        ≤ ∑ i : Fin D, |defect hl (bohrWardTraceMode lam m) (X i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin D, M m * W ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = M m * W ^ 2 * (D : ℝ) := by simp; ring
  -- Helper for splitting `|∫ f ∂μ|` over `Eᶜ` and `E`
  have hsplit_int : ∀ (g : (Fin D → ℝ) → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      Integrable g μ →
      (∀ X, order lam X → X ∉ E → |g X| ≤ A) →
      (∀ X, order lam X → |g X| ≤ B) →
      |∫ X, g X ∂μ| ≤ A + B * μ.real E := fun g A B hA hB hg hgood hall => by
    let maj (X : Fin D → ℝ) : ℝ := A + E.indicator (fun _ => B) X
    have hmaj_int : Integrable maj μ :=
      (integrable_const A).add ((integrable_const B).indicator hEm)
    have hae : ∀ᵐ X ∂μ, ‖g X‖ ≤ maj X := (inside lam D).mono fun X hX => by
      rw [Real.norm_eq_abs]; dsimp only [maj]
      by_cases hE : X ∈ E
      · rw [Set.indicator_of_mem hE]; linarith [hall X hX]
      · rw [Set.indicator_of_notMem hE]; linarith [hgood X hX hE]
    have h1 := norm_integral_le_of_norm_le hmaj_int hae
    rw [Real.norm_eq_abs] at h1
    refine h1.trans_eq ?_
    dsimp only [maj]
    rw [integral_add (integrable_const A) ((integrable_const B).indicator hEm),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hEm, smul_eq_mul, mul_comm]
  -- Step 5: Sharp unweighted Ward bound on `|∫ traceGap_m ∂μ|` (`O(M_m (D^{-1/4} + D Pr(E)))`!)
  have hmean_gap_sharp : ∀ m : ℕ,
      |∫ X, traceGap hl X m ∂μ| ≤ M m * (2 * (D : ℝ) ^ (-(1 / 4 : ℝ)) + W ^ 2 * (D : ℝ) * μ.real E) := fun m => by
    let fm := bohrWardTraceMode lam m
    let vm := lift lam fm
    have hfm4 : ContDiff ℝ 4 fm := bohrWardTraceMode_contDiff4 lam m
    have hvmF : Field (-W) W vm := lifted hl hfm4
    have hvm3 : ContDiff ℝ 3 vm := lift_reg hl hfm4
    have hV1 : ContDiff ℝ 1 (potential lam) := (regular hl).of_le (by norm_num)
    have hV2 : ContDiff ℝ 2 (potential lam) := (regular hl).of_le (by norm_num)
    have hcm := centered_mean hl hDpos hvmF hV1
    rw [zero_base hl bey hvmF hvm3] at hcm
    simp only [sub_zero] at hcm
    have hi_sec : Integrable (fun X : Fin D → ℝ => second hl X (chord vm)) μ :=
      wall_int hl hD2 (second_cont hl D hvmF.regular)
    have hi_xi : Integrable (fun X : Fin D → ℝ => delta hl X (xi hl (potential lam) vm)) μ :=
      wall_int hl hD2 (error_cont hl D (xi_smooth hl hV2 (hvm3.of_le (by norm_num))).continuous)
    rw [integral_sub hi_sec hi_xi] at hcm
    have h_eq_mean : (∫ X, traceGap hl X m ∂μ) =
        (D : ℝ) * error hl D vm - ∫ X, (D : ℝ) * delta hl X (defect hl fm) ∂μ := by
      have h1 : (∫ X, (D : ℝ) * delta hl X (xi hl (potential lam) vm) ∂μ) = (D : ℝ) * error hl D vm := by
        rw [integral_const_mul]; unfold error
        have hsec_eq : (∫ X, delta hl X (xi hl (potential lam) vm) ∂μ) = ∫ X, second hl X (chord vm) ∂μ := by linarith [hcm]
        rw [hsec_eq]
      have hi_def : Integrable (fun X : Fin D → ℝ => (D : ℝ) * delta hl X (defect hl fm)) μ :=
        wall_int hl hD2 (continuous_const.mul (error_cont hl D (defect_reg hl hfm4).continuous))
      have h2 : (∫ X, (D : ℝ) * delta hl X (xi hl (potential lam) vm) ∂μ) =
          (∫ X, traceGap hl X m ∂μ) + ∫ X, (D : ℝ) * delta hl X (defect hl fm) ∂μ := by
        have hpt : ∀ X : Fin D → ℝ, (D : ℝ) * delta hl X (xi hl (potential lam) vm) =
            traceGap hl X m + (D : ℝ) * delta hl X (defect hl fm) := hxi_decomp m
        simp_rw [hpt]
        exact integral_add (wall_int hl hD2 (gap_cont hl m D)) hi_def
      linarith
    rw [h_eq_mean]
    have herr_bd : |(D : ℝ) * error hl D vm| ≤ M m * (D : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have he := error_le hl hD2 hvmF.regular (hM_pos m).le (hpkg m).2.2.2.2.2.2.1
      rw [abs_mul, abs_of_pos hDR]
      have hD78 : (D : ℝ) * (D : ℝ) ^ (-(15 / 8 : ℝ)) = (D : ℝ) ^ (-(7 / 8 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (D : ℝ)]
        rw [← Real.rpow_add hDR]; congr 1; norm_num
      have h78_14 : (D : ℝ) ^ (-(7 / 8 : ℝ)) ≤ (D : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hDR1 (by norm_num)
      calc (D : ℝ) * |error hl D vm|
          ≤ (D : ℝ) * (M m * secondCost hl D) := mul_le_mul_of_nonneg_left he hDR.le
        _ ≤ (D : ℝ) * (M m * (D : ℝ) ^ (-(15 / 8 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc_le (hM_pos m).le) hDR.le
        _ = M m * ((D : ℝ) * (D : ℝ) ^ (-(15 / 8 : ℝ))) := by ring
        _ ≤ M m * (D : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hD78]; exact mul_le_mul_of_nonneg_left h78_14 (hM_pos m).le
    have hdef_bd : |∫ X, (D : ℝ) * delta hl X (defect hl fm) ∂μ| ≤
        M m * (D : ℝ) ^ (-(1 / 4 : ℝ)) + M m * W ^ 2 * (D : ℝ) * μ.real E :=
      hsplit_int _ _ _ (by positivity) (by positivity)
        (wall_int hl hD2 (continuous_const.mul (error_cont hl D (defect_reg hl hfm4).continuous)))
        (fun X hX hnr => hdef_good X hX hnr m) (fun X hX => hdef_all X hX m)
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨hD2, hnoop, fun m => (hmean_gap_sharp m).trans ?_, fun k m => ?_⟩
  · have hC_le_C2 : C ≤ (C + 1) ^ 2 := by nlinarith [sq_nonneg C]
    have hW2_le : W ^ 2 ≤ (W + 1) ^ 4 := by
      have h1 : W ≤ (W + 1) ^ 2 := by nlinarith [sq_nonneg W]
      calc W ^ 2 ≤ ((W + 1) ^ 2) ^ 2 := pow_le_pow_left₀ hW.le h1 2
        _ = (W + 1) ^ 4 := by ring
    have h1K : (1 : ℝ) ≤ (K_cost + 1) ^ 3 := one_le_pow₀ (by linarith)
    have h1W : (1 : ℝ) ≤ (W + 1) ^ 4 := one_le_pow₀ (by linarith)
    have h1R : (1 : ℝ) ≤ (wallChebBase lam + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h2C : 2 * C ≤ C_cov := by
      dsimp only [C_cov]
      have hprod : (1 : ℝ) ≤ (K_cost + 1) ^ 3 * (W + 1) ^ 4 * (wallChebBase lam + 1) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1K h1W) h1R
      calc 2 * C ≤ 500 * (C + 1) ^ 2 * 1 := by linarith [hC_le_C2]
        _ ≤ 500 * (C + 1) ^ 2 * ((K_cost + 1) ^ 3 * (W + 1) ^ 4 * (wallChebBase lam + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by ring
    have hCW2 : C * W ^ 2 ≤ C_cov := by
      dsimp only [C_cov]
      have hprod : (1 : ℝ) ≤ (K_cost + 1) ^ 3 * (wallChebBase lam + 1) ^ 2 :=
        one_le_mul_of_one_le_of_one_le h1K h1R
      have hCW : C * W ^ 2 ≤ (C + 1) ^ 2 * (W + 1) ^ 4 :=
        mul_le_mul hC_le_C2 hW2_le (sq_nonneg W) (by positivity)
      calc C * W ^ 2 ≤ 500 * ((C + 1) ^ 2 * (W + 1) ^ 4) * 1 := by linarith [hCW, mul_nonneg (sq_nonneg (C + 1)) (pow_nonneg (by linarith : 0 ≤ W + 1) 4)]
        _ ≤ 500 * ((C + 1) ^ 2 * (W + 1) ^ 4) * ((K_cost + 1) ^ 3 * (wallChebBase lam + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by ring
    dsimp only [M]
    have hfac : 0 ≤ ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m := by positivity
    have ht1 : 2 * C * (D : ℝ) ^ (-(1 / 4 : ℝ)) ≤ C_cov * (D : ℝ) ^ (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right h2C (by positivity)
    have ht2 : C * W ^ 2 * ((D : ℝ) * μ.real E) ≤ C_cov * ((D : ℝ) * μ.real E) :=
      mul_le_mul_of_nonneg_right hCW2 (by positivity)
    calc C * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m * (2 * (D : ℝ) ^ (-(1 / 4 : ℝ)) + W ^ 2 * (D : ℝ) * μ.real E)
        = (2 * C * (D : ℝ) ^ (-(1 / 4 : ℝ)) + C * W ^ 2 * ((D : ℝ) * μ.real E)) * (((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m) := by ring
      _ ≤ (C_cov * (D : ℝ) ^ (-(1 / 4 : ℝ)) + C_cov * ((D : ℝ) * μ.real E)) * (((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m) :=
          mul_le_mul_of_nonneg_right (add_le_add ht1 ht2) hfac
      _ = C_cov * ((m : ℝ) + 1) ^ 3 * wallChebBase lam ^ m * ((D : ℝ) ^ (-(1 / 4 : ℝ)) + (D : ℝ) * μ.real E) := by ring
  -- Step 6: Entrywise covariance bound for `(k, m)` via weighted Ward identity + clipping transfer!
  let fk := bohrWardTraceMode lam k
  let fm := bohrWardTraceMode lam m
  let vm := lift lam fm
  have hfm4 : ContDiff ℝ 4 fm := bohrWardTraceMode_contDiff4 lam m
  have hvmF : Field (-W) W vm := lifted hl hfm4
  have hvm3 : ContDiff ℝ 3 vm := lift_reg hl hfm4
  have hV2 : ContDiff ℝ 2 (potential lam) := (regular hl).of_le (by norm_num)
  -- 6A: Weighted Ward identity for `E[traceGap_k * traceGap_m]`
  have hward := ward_traceGap_identity bey hl hD2 k hvmF hvm3
  have hi_gg : Integrable (fun X : Fin D → ℝ => traceGap hl X k * traceGap hl X m) μ :=
    wall_int hl hD2 ((gap_cont hl k D).mul (gap_cont hl m D))
  have hi_gdef : Integrable (fun X : Fin D → ℝ =>
      traceGap hl X k * ((D : ℝ) * delta hl X (defect hl fm))) μ :=
    wall_int hl hD2 ((gap_cont hl k D).mul
      (continuous_const.mul (error_cont hl D (defect_reg hl hfm4).continuous)))
  have hi_gsec : Integrable (fun X : Fin D → ℝ =>
      traceGap hl X k * ((D : ℝ) * second hl X (chord vm))) μ :=
    wall_int hl hD2 ((gap_cont hl k D).mul (continuous_const.mul (second_cont hl D hvmF.regular)))
  have hward_cov : (∫ X, traceGap hl X k * traceGap hl X m ∂μ) -
        (if k = m then ((k : ℝ) + 1) / 4 else 0) =
      bias hl D (fun x => deriv fk x * vm x) +
      (∫ X, traceGap hl X k * ((D : ℝ) * second hl X (chord vm)) ∂μ) -
      (∫ X, traceGap hl X k * ((D : ℝ) * delta hl X (defect hl fm)) ∂μ) := by
    have hsplit_lhs : (∫ X, traceGap hl X k * ((D : ℝ) * delta hl X (xi hl (potential lam) vm)) ∂μ) =
        (∫ X, traceGap hl X k * traceGap hl X m ∂μ) +
        (∫ X, traceGap hl X k * ((D : ℝ) * delta hl X (defect hl fm)) ∂μ) := by
      have hpt : ∀ X, traceGap hl X k * ((D : ℝ) * delta hl X (xi hl (potential lam) vm)) =
          traceGap hl X k * traceGap hl X m + traceGap hl X k * ((D : ℝ) * delta hl X (defect hl fm)) := fun X => by
        rw [hxi_decomp m X, mul_add]
      simp_rw [hpt]
      exact integral_add hi_gg hi_gdef
    have hsamp_eq : (∫ X, sample X (fun x => deriv fk x * vm x) ∂μ) =
        (if k = m then ((k : ℝ) + 1) / 4 else 0) + bias hl D (fun x => deriv fk x * vm x) := by
      have hpt : ∀ X : Fin D → ℝ, sample X (fun x => deriv fk x * vm x) =
          (∫ x, deriv fk x * vm x ∂(qLaw hl : Measure ℝ)) + delta hl X (fun x => deriv fk x * vm x) := fun X => by
        unfold delta; ring
      simp_rw [hpt]
      have h_int_d : Integrable (fun X : Fin D → ℝ => delta hl X (fun x => deriv fk x * vm x)) μ :=
        wall_int hl hD2 (error_cont hl D (((trace_smooth k lam).continuous_deriv le_rfl).mul hvmF.regular.continuous))
      rw [integral_add (integrable_const _) h_int_d,
        integral_const, probReal_univ, one_smul, integral_deriv_traceMode_mul_lift hl k m]
      rfl
    linarith
  -- Bound Term 1: `|bias (f_k' * v_m)| ≤ 2 * M k * M m * D^{-15/16}`
  have hterm1 : |bias hl D (fun x => deriv fk x * vm x)| ≤ 2 * M k * M m * (D : ℝ) ^ (-(5 / 24 : ℝ)) := by
    have hfk2 : ContDiff ℝ 2 fk := (bohrWardTraceMode_contDiff4 lam k).of_le (by norm_num)
    have hlip_prod : Lip W (2 * M k * M m) (fun x => deriv fk x * vm x) := by
      refine lip_diff (f' := fun x => deriv (deriv fk) x * vm x + deriv fk x * deriv vm x)
        (fun x => (((show ContDiff ℝ (1 + 1) fk by simpa using hfk2).deriv'.differentiable one_ne_zero x).hasDerivAt).mul
          (hvmF.regular.differentiable one_ne_zero x).hasDerivAt) fun x hx => ?_
      have h1 := (hpkg k).2.2.1 x hx
      have h2 := (hpkg k).2.2.2.1 x hx
      have h3 := (hpkg m).2.2.2.2.1 x hx
      have h4 := (hpkg m).2.2.2.2.2.1 x hx
      have hm1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk13 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith
      have hk23 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith
      have h1' : |deriv fk x| ≤ M k := h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk13 hC.le) (by positivity))
      have h2' : |deriv (deriv fk) x| ≤ M k := h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk23 hC.le) (by positivity))
      have htri : |deriv (deriv fk) x * vm x + deriv fk x * deriv vm x| ≤ M k * M m + M k * M m :=
        (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul h2' h3 (abs_nonneg _) (hM_pos k).le)
          (by rw [abs_mul]; exact mul_le_mul h1' h4 (abs_nonneg _) (hM_pos k).le))
      linarith
    have hbi := bias_le hl hD2 (((trace_smooth k lam).continuous_deriv le_rfl).mul hvmF.regular.continuous)
      (by positivity) hlip_prod
    have hpow : (D : ℝ) ^ (-(15 / 16 : ℝ)) ≤ (D : ℝ) ^ (-(5 / 24 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hDR1 (by norm_num)
    exact hbi.trans (mul_le_mul_of_nonneg_left (hfc_le.trans hpow) (by positivity))
  -- Bound Term 2: `|∫ traceGap_k * (D * second (chord vm))|`
  have hterm2 : |∫ X, traceGap hl X k * ((D : ℝ) * second hl X (chord vm)) ∂μ| ≤
      K_cost ^ 3 * M k * M m * (D : ℝ) ^ (-(5 / 24 : ℝ)) + 8 * M k * M m * (D : ℝ) ^ 2 * μ.real E := by
    have hsec_all : ∀ X, order lam X → |second hl X (chord vm)| ≤ 4 * M m := fun X hX => by
      have hch_bd : ∀ x, |x| ≤ W → ∀ y, |y| ≤ W → |chord vm x y| ≤ M m := fun x hx y hy => by
        unfold chord
        rw [← Real.norm_eq_abs]
        have hseg_ae : ∀ᵐ t : ℝ ∂seg, t ∈ Set.Icc (0 : ℝ) 1 := by
          unfold seg
          exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => Set.Ioc_subset_Icc_self ht
        refine (norm_integral_le_of_norm_le_const (C := M m) (hseg_ae.mono fun t ht => ?_)).trans_eq ?_
        · rw [Real.norm_eq_abs]
          have hltW : |line x y t| ≤ W := by
            unfold line
            have hx' := abs_le.mp hx
            have hy' := abs_le.mp hy
            have ht0 : 0 ≤ t := ht.1
            have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
            exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          exact (hpkg m).2.2.2.2.2.1 (line x y t) hltW
        · have hseg_univ : seg.real Set.univ = 1 := by
            unfold seg
            rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc]
            norm_num
          rw [hseg_univ, mul_one]
      rw [square_expansion hl hvmF.regular]
      have h1 : |sample X (fun x => sample X (chord vm x))| ≤ M m := by
        unfold sample
        rw [abs_mul, abs_inv, abs_of_pos hDR]
        have hs1 : ∀ i, |((D : ℝ)⁻¹ * ∑ j : Fin D, chord vm (X i) (X j))| ≤ M m := fun i => by
          rw [abs_mul, abs_inv, abs_of_pos hDR]
          have hs2 : |∑ j : Fin D, chord vm (X i) (X j)| ≤ (D : ℝ) * M m :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun j _ => hch_bd (X i) (hX i) (X j) (hX j)).trans_eq (by simp))
          calc (D : ℝ)⁻¹ * |∑ j : Fin D, chord vm (X i) (X j)|
              ≤ (D : ℝ)⁻¹ * ((D : ℝ) * M m) := mul_le_mul_of_nonneg_left hs2 (inv_nonneg.mpr hDR.le)
            _ = M m := by field_simp [hDR.ne']
        have hsum : |∑ i : Fin D, (D : ℝ)⁻¹ * ∑ j : Fin D, chord vm (X i) (X j)| ≤ (D : ℝ) * M m :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ => hs1 i).trans_eq (by simp))
        calc (D : ℝ)⁻¹ * |∑ i : Fin D, (D : ℝ)⁻¹ * ∑ j : Fin D, chord vm (X i) (X j)|
            ≤ (D : ℝ)⁻¹ * ((D : ℝ) * M m) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hDR.le)
          _ = M m := by field_simp [hDR.ne']
      have hmarg_bd : ∀ x, |x| ≤ W → |marginal hl vm x| ≤ M m := fun x hx => by
        unfold marginal; rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := M m) ((q_band hl).mono fun y hy => by
          rw [Real.norm_eq_abs]; exact hch_bd x hx y ((abs_le.mpr hy).trans (band_inside hl).le))).trans_eq
          (by rw [probReal_univ, mul_one])
      have h2 : |sample X (marginal hl vm)| ≤ M m := by
        unfold sample; rw [abs_mul, abs_inv, abs_of_pos hDR]
        have hsum : |∑ i : Fin D, marginal hl vm (X i)| ≤ (D : ℝ) * M m :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ => hmarg_bd (X i) (hX i)).trans_eq (by simp))
        calc (D : ℝ)⁻¹ * |∑ i : Fin D, marginal hl vm (X i)|
            ≤ (D : ℝ)⁻¹ * ((D : ℝ) * M m) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hDR.le)
          _ = M m := by field_simp [hDR.ne']
      have h3 : |∫ x, marginal hl vm x ∂(qLaw hl : Measure ℝ)| ≤ M m := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := M m) ((q_band hl).mono fun x hx => by
          rw [Real.norm_eq_abs]; exact hmarg_bd x ((abs_le.mpr hx).trans (band_inside hl).le))).trans_eq
          (by rw [probReal_univ, mul_one])
      calc |sample X (fun x => sample X (chord vm x)) - 2 * sample X (marginal hl vm) +
              ∫ x, marginal hl vm x ∂(qLaw hl : Measure ℝ)|
          ≤ |sample X (fun x => sample X (chord vm x)) - 2 * sample X (marginal hl vm)| +
              |∫ x, marginal hl vm x ∂(qLaw hl : Measure ℝ)| := abs_add_le _ _
        _ ≤ (|sample X (fun x => sample X (chord vm x))| + |2 * sample X (marginal hl vm)|) + M m :=
              add_le_add (abs_sub _ _) h3
        _ = |sample X (fun x => sample X (chord vm x))| + 2 * |sample X (marginal hl vm)| + M m := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 4 * M m := by linarith
    refine hsplit_int _ _ _ (by positivity) (by positivity) hi_gsec ?_ ?_
    · intro X hX hnr
      rw [abs_mul, abs_mul, abs_of_pos hDR]
      have hg1 := (hgap_good X hX hnr k).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hclip_le_M k) hKcost.le) (by positivity))
      have hsec1 : |second hl X (chord vm)| ≤ M m * K_cost ^ 2 * (D : ℝ) ^ (-(23 / 12 : ℝ)) := by
        have hdp := double_price hl hDpos (band_inside hl).le hX (chord_cont hvmF.regular)
          (hM_pos m).le (hpkg m).2.2.2.2.2.2.1
        have hcsq : cost hl X ^ 2 ≤ K_cost ^ 2 * (D : ℝ) ^ (-(23 / 12 : ℝ)) := by
          calc cost hl X ^ 2
              ≤ (K_cost * (D : ℝ) ^ (-(23 / 24 : ℝ))) ^ 2 := pow_le_pow_left₀ (positive_cost hl) (hcost_good X hnr) 2
            _ = K_cost ^ 2 * (D : ℝ) ^ (-(23 / 12 : ℝ)) := by
                rw [mul_pow, ← Real.rpow_mul_natCast hDR.le]; congr 2; norm_num
        exact hdp.trans (by nlinarith [hM_pos m])
      have hexp : (D : ℝ) ^ (1 / 24 : ℝ) * ((D : ℝ) * (D : ℝ) ^ (-(23 / 12 : ℝ))) = (D : ℝ) ^ (-(7 / 8 : ℝ)) := by
        conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (D : ℝ)]
        rw [← Real.rpow_add hDR, ← Real.rpow_add hDR]; congr 1; norm_num
      have h78 : (D : ℝ) ^ (-(7 / 8 : ℝ)) ≤ (D : ℝ) ^ (-(5 / 24 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hDR1 (by norm_num)
      calc |traceGap hl X k| * ((D : ℝ) * |second hl X (chord vm)|)
          ≤ (K_cost * M k * (D : ℝ) ^ (1 / 24 : ℝ)) * ((D : ℝ) * (M m * K_cost ^ 2 * (D : ℝ) ^ (-(23 / 12 : ℝ)))) :=
            mul_le_mul hg1 (mul_le_mul_of_nonneg_left hsec1 hDR.le) (by positivity) (by positivity)
        _ = K_cost ^ 3 * M k * M m * ((D : ℝ) ^ (1 / 24 : ℝ) * ((D : ℝ) * (D : ℝ) ^ (-(23 / 12 : ℝ)))) := by ring
        _ ≤ K_cost ^ 3 * M k * M m * (D : ℝ) ^ (-(5 / 24 : ℝ)) := by
            rw [hexp]; exact mul_le_mul_of_nonneg_left h78 (by positivity)
    · intro X hX
      rw [abs_mul, abs_mul, abs_of_pos hDR]
      have h1 := hgap_all X hX k
      have h2 := hsec_all X hX
      calc |traceGap hl X k| * ((D : ℝ) * |second hl X (chord vm)|)
          ≤ (2 * (D : ℝ) * M k) * ((D : ℝ) * (4 * M m)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hDR.le) (by positivity) (by positivity)
        _ = 8 * M k * M m * (D : ℝ) ^ 2 := by ring
  -- Bound Term 3: `|∫ traceGap_k * (D * delta (defect fm))|`
  have hterm3 : |∫ X, traceGap hl X k * ((D : ℝ) * delta hl X (defect hl fm)) ∂μ| ≤
      K_cost * M k * M m * (D : ℝ) ^ (-(5 / 24 : ℝ)) + 2 * W ^ 2 * M k * M m * (D : ℝ) ^ 2 * μ.real E := by
    refine hsplit_int _ _ _ (by positivity) (by positivity) hi_gdef ?_ ?_
    · intro X hX hnr
      rw [abs_mul]
      have hg1 := (hgap_good X hX hnr k).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hclip_le_M k) hKcost.le) (by positivity))
      have hd1 := hdef_good X hX hnr m
      have hexp : (D : ℝ) ^ (1 / 24 : ℝ) * (D : ℝ) ^ (-(1 / 4 : ℝ)) = (D : ℝ) ^ (-(5 / 24 : ℝ)) := by
        rw [← Real.rpow_add hDR]; congr 1; norm_num
      calc |traceGap hl X k| * |(D : ℝ) * delta hl X (defect hl fm)|
          ≤ (K_cost * M k * (D : ℝ) ^ (1 / 24 : ℝ)) * (M m * (D : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul hg1 hd1 (abs_nonneg _) (by positivity)
        _ = K_cost * M k * M m * ((D : ℝ) ^ (1 / 24 : ℝ) * (D : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
        _ = K_cost * M k * M m * (D : ℝ) ^ (-(5 / 24 : ℝ)) := by rw [hexp]
    · intro X hX
      rw [abs_mul]
      calc |traceGap hl X k| * |(D : ℝ) * delta hl X (defect hl fm)|
          ≤ (2 * (D : ℝ) * M k) * (M m * W ^ 2 * (D : ℝ)) :=
            mul_le_mul (hgap_all X hX k) (hdef_all X hX m) (abs_nonneg _) (by positivity)
        _ = 2 * W ^ 2 * M k * M m * (D : ℝ) ^ 2 := by ring
  -- 6B: Unclipped centered covariance `E[modes_k * modes_m] = E[traceGap_k * traceGap_m] - E[traceGap_k] * E[traceGap_m]`
  have hmodes_cov_eq : (∫ X, modes lam X k * modes lam X m ∂μ) =
      (∫ X, traceGap hl X k * traceGap hl X m ∂μ) -
        (∫ X, traceGap hl X k ∂μ) * (∫ X, traceGap hl X m ∂μ) := by
    let μk := ∫ Y, traceGap hl Y k ∂μ
    let μm := ∫ Y, traceGap hl Y m ∂μ
    have hpt : ∀ X, modes lam X k * modes lam X m =
        traceGap hl X k * traceGap hl X m - (μm * traceGap hl X k + (μk * traceGap hl X m - μk * μm)) := fun X => by
      rw [gap_center hl k hD2 X, gap_center hl m hD2 X]; ring
    simp_rw [hpt]
    have hik : Integrable (fun X : Fin D → ℝ => μm * traceGap hl X k) μ :=
      (wall_int hl hD2 (gap_cont hl k D)).const_mul μm
    have him : Integrable (fun X : Fin D → ℝ => μk * traceGap hl X m) μ :=
      (wall_int hl hD2 (gap_cont hl m D)).const_mul μk
    have himc : Integrable (fun X : Fin D → ℝ => μk * traceGap hl X m - μk * μm) μ :=
      him.sub (integrable_const _)
    have hrest : Integrable (fun X : Fin D → ℝ => μm * traceGap hl X k + (μk * traceGap hl X m - μk * μm)) μ :=
      hik.add himc
    rw [integral_sub hi_gg hrest, integral_add hik himc, integral_sub him (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [μk, μm]; ring
  have hmean_prod_bd : |(∫ X, traceGap hl X k ∂μ) * (∫ X, traceGap hl X m ∂μ)| ≤
      (4 + 4 * W ^ 2 + W ^ 4) * M k * M m * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 2 * μ.real E) := by
    rw [abs_mul]
    have hk := hmean_gap_sharp k
    have hm := hmean_gap_sharp m
    have hD12 : (D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (D : ℝ) ^ (-(5 / 24 : ℝ)) := by
      rw [← Real.rpow_add hDR]
      exact Real.rpow_le_rpow_of_exponent_le hDR1 (by norm_num)
    have hD34 : (D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ) ≤ (D : ℝ) ^ 2 := by
      calc (D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ)
          ≤ 1 * (D : ℝ) := mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hDR1 (by norm_num)) hDR.le
        _ ≤ (D : ℝ) ^ 2 := by nlinarith
    have hPr2 : μ.real E * μ.real E ≤ μ.real E := mul_le_of_le_one_right hPr_nn hPr_le1
    have hfac : (2 * (D : ℝ) ^ (-(1 / 4 : ℝ)) + W ^ 2 * (D : ℝ) * μ.real E) *
        (2 * (D : ℝ) ^ (-(1 / 4 : ℝ)) + W ^ 2 * (D : ℝ) * μ.real E) ≤
        (4 + 4 * W ^ 2 + W ^ 4) * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 2 * μ.real E) := by
      have h1 : 4 * ((D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ) ^ (-(1 / 4 : ℝ))) ≤ 4 * (D : ℝ) ^ (-(5 / 24 : ℝ)) := by linarith
      have h2 : 4 * W ^ 2 * ((D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ)) * μ.real E ≤ 4 * W ^ 2 * (D : ℝ) ^ 2 * μ.real E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD34 (by positivity)) hPr_nn
      have h3 : W ^ 4 * (D : ℝ) ^ 2 * (μ.real E * μ.real E) ≤ W ^ 4 * (D : ℝ) ^ 2 * μ.real E :=
        mul_le_mul_of_nonneg_left hPr2 (by positivity)
      have hnn1 : 0 ≤ (D : ℝ) ^ (-(5 / 24 : ℝ)) := by positivity
      have hnn2 : 0 ≤ (D : ℝ) ^ 2 * μ.real E := by positivity
      have hexp_lhs : (2 * (D : ℝ) ^ (-(1 / 4 : ℝ)) + W ^ 2 * (D : ℝ) * μ.real E) *
            (2 * (D : ℝ) ^ (-(1 / 4 : ℝ)) + W ^ 2 * (D : ℝ) * μ.real E) =
          4 * ((D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ) ^ (-(1 / 4 : ℝ))) +
          4 * W ^ 2 * ((D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ)) * μ.real E +
          W ^ 4 * (D : ℝ) ^ 2 * (μ.real E * μ.real E) := by ring
      have hexp_rhs : (4 + 4 * W ^ 2 + W ^ 4) * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 2 * μ.real E) =
          4 * (D : ℝ) ^ (-(5 / 24 : ℝ)) + 4 * W ^ 2 * (D : ℝ) ^ 2 * μ.real E + W ^ 4 * (D : ℝ) ^ 2 * μ.real E +
          (4 * (D : ℝ) ^ 2 * μ.real E + (4 * W ^ 2 + W ^ 4) * (D : ℝ) ^ (-(5 / 24 : ℝ))) := by ring
      have hextra : 0 ≤ 4 * (D : ℝ) ^ 2 * μ.real E + (4 * W ^ 2 + W ^ 4) * (D : ℝ) ^ (-(5 / 24 : ℝ)) := by
        have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
        have hW4 : 0 ≤ W ^ 4 := pow_nonneg hW.le 4
        positivity
      rw [hexp_lhs, hexp_rhs]; linarith [h1, h2, h3, hextra]
    calc |∫ X, traceGap hl X k ∂μ| * |∫ X, traceGap hl X m ∂μ|
        ≤ (M k * (2 * (D : ℝ) ^ (-(1 / 4 : ℝ)) + W ^ 2 * (D : ℝ) * μ.real E)) *
          (M m * (2 * (D : ℝ) ^ (-(1 / 4 : ℝ)) + W ^ 2 * (D : ℝ) * μ.real E)) :=
          mul_le_mul hk hm (abs_nonneg _) (by positivity)
      _ = M k * M m * ((2 * (D : ℝ) ^ (-(1 / 4 : ℝ)) + W ^ 2 * (D : ℝ) * μ.real E) *
            (2 * (D : ℝ) ^ (-(1 / 4 : ℝ)) + W ^ 2 * (D : ℝ) * μ.real E)) := by ring
      _ ≤ (4 + 4 * W ^ 2 + W ^ 4) * M k * M m * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 2 * μ.real E) := by
          have := mul_le_mul_of_nonneg_left hfac (mul_nonneg (hM_pos k).le (hM_pos m).le)
          linarith
  -- 6C: Clipping transfer `|E[U_k U_m] - E[modes_k modes_m]|` (controlled purely by `D^3 * Pr(E)`!)
  let Mp (n : ℕ) : ℝ := C * ((n : ℝ) + 1) ^ 5 * wallChebBase lam ^ n
  have hM_le_Mp : ∀ n, M n ≤ Mp n := fun n => by
    dsimp only [M, Mp]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have h35 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 5 := by
      calc ((n : ℝ) + 1) ^ 3 = ((n : ℝ) + 1) ^ 3 * 1 := (mul_one _).symm
        _ ≤ ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hn1) (by positivity)
        _ = ((n : ℝ) + 1) ^ 5 := by ring
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h35 hC.le) (by positivity)
  have hth_le_DMp : ∀ n, threshold lam D n ≤ (D : ℝ) * Mp n := fun n => by
    unfold threshold
    have hD18 : (D : ℝ) ^ (1 / 8 : ℝ) ≤ (D : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (D : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hDR1 (by norm_num)
    have hcp := (hpkg n).1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have h45 : ((n : ℝ) + 1) ^ 4 ≤ ((n : ℝ) + 1) ^ 5 := by
      calc ((n : ℝ) + 1) ^ 4 = ((n : ℝ) + 1) ^ 4 * 1 := (mul_one _).symm
        _ ≤ ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = ((n : ℝ) + 1) ^ 5 := by ring
    calc (D : ℝ) ^ (1 / 8 : ℝ) * ((n : ℝ) + 1) ^ 2 * bohrWardModeClipPrice lam n
        ≤ (D : ℝ) * ((n : ℝ) + 1) ^ 2 * (C * ((n : ℝ) + 1) ^ 2 * wallChebBase lam ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hD18 (by positivity)) hcp (clip_price_pos hl n).le (by positivity)
      _ = (D : ℝ) * (C * ((n : ℝ) + 1) ^ 4 * wallChebBase lam ^ n) := by ring
      _ ≤ (D : ℝ) * Mp n := by
          dsimp only [Mp]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h45 hC.le) (by positivity)) hDR.le
  have hmodes_all : ∀ (n : ℕ) (X : Fin D → ℝ), order lam X → |modes lam X n| ≤ 4 * (D : ℝ) * Mp n := fun n X hX => by
    rw [gap_center hl n hD2 X]
    have h1 := (hgap_all X hX n).trans (mul_le_mul_of_nonneg_left (hM_le_Mp n) (by positivity))
    have hD16_D : (D : ℝ) ^ (1 / 16 : ℝ) ≤ (D : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (D : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hDR1 (by norm_num)
    have h2 : |∫ Y, traceGap hl Y n ∂μ| ≤ (D : ℝ) * Mp n := by
      refine (hmean_gap_rough n).trans ?_
      have hcp := (hclip_le_M n).trans (hM_le_Mp n)
      calc bohrWardModeClipPrice lam n * (D : ℝ) ^ (1 / 16 : ℝ)
          ≤ Mp n * (D : ℝ) := mul_le_mul hcp hD16_D (by positivity) (by dsimp only [Mp]; positivity)
        _ = (D : ℝ) * Mp n := mul_comm _ _
    have hnn_dm : 0 ≤ (D : ℝ) * Mp n := by dsimp only [Mp]; positivity
    exact (abs_sub _ _).trans (by linarith)
  have hclip_mean_bd : ∀ n : ℕ, |∫ X, clipped lam n X ∂μ| ≤ 5 * (D : ℝ) * Mp n * μ.real E := fun n => by
    have hzero_m : (∫ X, modes lam X n ∂μ) = 0 := by
      simp_rw [gap_center hl n hD2]
      rw [integral_sub (wall_int hl hD2 (gap_cont hl n D)) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      exact _root_.sub_self _
    have heq : (∫ X, clipped lam n X ∂μ) = ∫ X, (clipped lam n X - modes lam X n) ∂μ := by
      rw [integral_sub (wall_int hl hD2 (clip_cont n lam D)) (wall_int hl hD2 (modes_cont hl hD2 n)),
        hzero_m, sub_zero]
    rw [heq]
    have hsp := hsplit_int (fun X => clipped lam n X - modes lam X n) 0 (5 * (D : ℝ) * Mp n) le_rfl (by dsimp only [Mp]; positivity)
      ((wall_int hl hD2 (clip_cont n lam D)).sub (wall_int hl hD2 (modes_cont hl hD2 n)))
      (fun X hX hnr => by dsimp only; rw [hnoop X hX hnr n, _root_.sub_self, abs_zero])
      (fun X hX => by
        dsimp only
        have h1 := (clip_bound hl n (D := D) (X := X)).trans (hth_le_DMp n)
        have h2 := hmodes_all n X hX
        exact (abs_sub _ _).trans (by linarith))
    linarith
  have hclip_cov_diff : |(∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ) -
        (∫ X, modes lam X k * modes lam X m ∂μ)| ≤
      100 * (D : ℝ) ^ 2 * Mp k * Mp m * μ.real E := by
    have hi_uu : Integrable (fun X => centeredClippedMode lam D k X * centeredClippedMode lam D m X) μ :=
      wall_int hl hD2 ((centeredClippedMode_cont lam D k).mul (centeredClippedMode_cont lam D m))
    have hi_mm : Integrable (fun X => modes lam X k * modes lam X m) μ :=
      wall_int hl hD2 ((modes_cont hl hD2 k).mul (modes_cont hl hD2 m))
    rw [← integral_sub hi_uu hi_mm]
    have hsp := hsplit_int (fun X => centeredClippedMode lam D k X * centeredClippedMode lam D m X -
          modes lam X k * modes lam X m)
      (30 * (D : ℝ) ^ 2 * Mp k * Mp m * μ.real E) (20 * (D : ℝ) ^ 2 * Mp k * Mp m)
      (by dsimp only [Mp]; positivity) (by dsimp only [Mp]; positivity)
      (hi_uu.sub hi_mm)
      (fun X hX hnr => by
        dsimp only
        have hdk : centeredClippedMode lam D k X - modes lam X k = -(∫ Y, clipped lam k Y ∂μ) := by
          unfold centeredClippedMode; rw [hnoop X hX hnr k]; ring
        have hdm : centeredClippedMode lam D m X - modes lam X m = -(∫ Y, clipped lam m Y ∂μ) := by
          unfold centeredClippedMode; rw [hnoop X hX hnr m]; ring
        have halg : centeredClippedMode lam D k X * centeredClippedMode lam D m X - modes lam X k * modes lam X m =
            (centeredClippedMode lam D k X - modes lam X k) * centeredClippedMode lam D m X +
            modes lam X k * (centeredClippedMode lam D m X - modes lam X m) := by ring
        rw [halg, hdk, hdm]
        have hUm : |centeredClippedMode lam D m X| ≤ 2 * (D : ℝ) * Mp m :=
          (centeredClippedMode_abs_le hl hD2 m X).trans (by linarith [hth_le_DMp m])
        have hMk : |modes lam X k| ≤ 4 * (D : ℝ) * Mp k := hmodes_all k X hX
        have hck := hclip_mean_bd k
        have hcm := hclip_mean_bd m
        have h1 : |-(∫ Y, clipped lam k Y ∂μ) * centeredClippedMode lam D m X| ≤
            (5 * (D : ℝ) * Mp k * μ.real E) * (2 * (D : ℝ) * Mp m) := by
          rw [abs_mul, abs_neg]
          exact mul_le_mul hck hUm (abs_nonneg _) (by dsimp only [Mp]; positivity)
        have h2 : |modes lam X k * -(∫ Y, clipped lam m Y ∂μ)| ≤
            (4 * (D : ℝ) * Mp k) * (5 * (D : ℝ) * Mp m * μ.real E) := by
          rw [abs_mul, abs_neg]
          exact mul_le_mul hMk hcm (abs_nonneg _) (by dsimp only [Mp]; positivity)
        have htri : |-(∫ Y, clipped lam k Y ∂μ) * centeredClippedMode lam D m X +
              modes lam X k * -(∫ Y, clipped lam m Y ∂μ)| ≤
            |-(∫ Y, clipped lam k Y ∂μ) * centeredClippedMode lam D m X| +
              |modes lam X k * -(∫ Y, clipped lam m Y ∂μ)| := abs_add_le _ _
        have hnn : 0 ≤ (D : ℝ) ^ 2 * Mp k * Mp m * μ.real E := by dsimp only [Mp]; positivity
        linarith)
      (fun X hX => by
        dsimp only
        have hUk : |centeredClippedMode lam D k X| ≤ 2 * (D : ℝ) * Mp k :=
          (centeredClippedMode_abs_le hl hD2 k X).trans (by linarith [hth_le_DMp k])
        have hUm : |centeredClippedMode lam D m X| ≤ 2 * (D : ℝ) * Mp m :=
          (centeredClippedMode_abs_le hl hD2 m X).trans (by linarith [hth_le_DMp m])
        have hMk : |modes lam X k| ≤ 4 * (D : ℝ) * Mp k := hmodes_all k X hX
        have hMm : |modes lam X m| ≤ 4 * (D : ℝ) * Mp m := hmodes_all m X hX
        have h1 : |centeredClippedMode lam D k X * centeredClippedMode lam D m X| ≤
            (2 * (D : ℝ) * Mp k) * (2 * (D : ℝ) * Mp m) := by
          rw [abs_mul]; exact mul_le_mul hUk hUm (abs_nonneg _) (by dsimp only [Mp]; positivity)
        have h2 : |modes lam X k * modes lam X m| ≤ (4 * (D : ℝ) * Mp k) * (4 * (D : ℝ) * Mp m) := by
          rw [abs_mul]; exact mul_le_mul hMk hMm (abs_nonneg _) (by dsimp only [Mp]; positivity)
        have htri : |centeredClippedMode lam D k X * centeredClippedMode lam D m X -
              modes lam X k * modes lam X m| ≤
            |centeredClippedMode lam D k X * centeredClippedMode lam D m X| +
              |modes lam X k * modes lam X m| := abs_sub _ _
        linarith)
    have hnn : 0 ≤ (D : ℝ) ^ 2 * Mp k * Mp m * μ.real E := by dsimp only [Mp]; positivity
    linarith
  -- Step 7: Combine 6A, 6B, 6C cleanly into the single `C_cov` bound!
  have htot : |(∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ) -
        (if k = m then ((k : ℝ) + 1) / 4 else 0)| ≤
      |(∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ) -
        (∫ X, modes lam X k * modes lam X m ∂μ)| +
      |bias hl D (fun x => deriv fk x * vm x)| +
      |∫ X, traceGap hl X k * ((D : ℝ) * second hl X (chord vm)) ∂μ| +
      |∫ X, traceGap hl X k * ((D : ℝ) * delta hl X (defect hl fm)) ∂μ| +
      |(∫ X, traceGap hl X k ∂μ) * (∫ X, traceGap hl X m ∂μ)| := by
    let A1 : ℝ := ∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ
    let A2 : ℝ := ∫ X, modes lam X k * modes lam X m ∂μ
    let A3 : ℝ := ∫ X, traceGap hl X k * traceGap hl X m ∂μ
    let B0 : ℝ := if k = m then ((k : ℝ) + 1) / 4 else 0
    let B1 : ℝ := bias hl D (fun x => deriv fk x * vm x)
    let B2 : ℝ := ∫ X, traceGap hl X k * ((D : ℝ) * second hl X (chord vm)) ∂μ
    let B3 : ℝ := ∫ X, traceGap hl X k * ((D : ℝ) * delta hl X (defect hl fm)) ∂μ
    let B4 : ℝ := (∫ X, traceGap hl X k ∂μ) * (∫ X, traceGap hl X m ∂μ)
    have h1 : A1 - B0 = (A1 - A2) + (B1 + B2 - B3 - B4) := by
      have hw : A3 - B0 = B1 + B2 - B3 := hward_cov
      have hm : A2 = A3 - B4 := hmodes_cov_eq
      linarith
    change |A1 - B0| ≤ |A1 - A2| + |B1| + |B2| + |B3| + |B4|
    rw [h1]
    have hstep1 : |(A1 - A2) + (B1 + B2 - B3 - B4)| ≤ |A1 - A2| + |B1 + B2 - B3 - B4| := abs_add_le _ _
    have hstep2 : |B1 + B2 - B3 - B4| ≤ |B1 + B2 - B3| + |B4| := abs_sub _ _
    have hstep3 : |B1 + B2 - B3| ≤ |B1 + B2| + |B3| := abs_sub _ _
    have hstep4 : |B1 + B2| ≤ |B1| + |B2| := abs_add_le _ _
    linarith
  have hMM_le : M k * M m ≤ Mp k * Mp m :=
    mul_le_mul (hM_le_Mp k) (hM_le_Mp m) (hM_pos m).le (by dsimp only [Mp]; positivity)
  have hD2_D3 : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 3 := by
    have : (D : ℝ) ^ 2 * 1 ≤ (D : ℝ) ^ 2 * (D : ℝ) := mul_le_mul_of_nonneg_left hDR1 (sq_nonneg _)
    linarith [show (D : ℝ) ^ 2 * (D : ℝ) = (D : ℝ) ^ 3 by ring]
  have hMp_prod : Mp k * Mp m = C ^ 2 * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 5 * wallChebBase lam ^ (k + m) := by
    dsimp only [Mp]; rw [pow_add, mul_pow]; ring
  have hcoeff_bd : (2 + K_cost ^ 3 + K_cost + (4 + 4 * W ^ 2 + W ^ 4) + 100 + 8 + 2 * W ^ 2) * C ^ 2 ≤ C_cov := by
    dsimp only [C_cov]
    have hK1 : 1 ≤ K_cost + 1 := by linarith
    have hK3 : K_cost ^ 3 + K_cost + 2 ≤ 2 * (K_cost + 1) ^ 3 := by
      have hsub : 2 * (K_cost + 1) ^ 3 - (K_cost ^ 3 + K_cost + 2) = K_cost ^ 3 + 6 * K_cost ^ 2 + 5 * K_cost := by ring
      have : 0 ≤ K_cost ^ 3 + 6 * K_cost ^ 2 + 5 * K_cost := by positivity
      linarith
    have hW1 : 1 ≤ W + 1 := by linarith
    have hW4 : 4 + 4 * W ^ 2 + W ^ 4 + 100 + 8 + 2 * W ^ 2 ≤ 200 * (W + 1) ^ 4 := by
      have hsub : 200 * (W + 1) ^ 4 - (4 + 4 * W ^ 2 + W ^ 4 + 100 + 8 + 2 * W ^ 2) =
          199 * W ^ 4 + 800 * W ^ 3 + 1194 * W ^ 2 + 800 * W + 88 := by ring
      have : 0 ≤ 199 * W ^ 4 + 800 * W ^ 3 + 1194 * W ^ 2 + 800 * W + 88 := by positivity
      linarith
    have hR2 : 1 ≤ (wallChebBase lam + 1) ^ 2 := one_le_pow₀ (by linarith)
    have hC2 : C ^ 2 ≤ (C + 1) ^ 2 := pow_le_pow_left₀ hC.le (by linarith) 2
    have hsum : 2 + K_cost ^ 3 + K_cost + (4 + 4 * W ^ 2 + W ^ 4) + 100 + 8 + 2 * W ^ 2 ≤
        500 * (K_cost + 1) ^ 3 * (W + 1) ^ 4 := by
      have h1 : 1 ≤ (K_cost + 1) ^ 3 := one_le_pow₀ hK1
      have h2 : 1 ≤ (W + 1) ^ 4 := one_le_pow₀ hW1
      have hKa : 2 * (K_cost + 1) ^ 3 ≤ 2 * (K_cost + 1) ^ 3 * (W + 1) ^ 4 :=
        le_mul_of_one_le_right (by positivity) h2
      have hWb : 200 * (W + 1) ^ 4 ≤ 200 * (K_cost + 1) ^ 3 * (W + 1) ^ 4 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 200)) (pow_nonneg (by linarith : 0 ≤ W + 1) 4)
        linarith
      have hpos : 0 ≤ (K_cost + 1) ^ 3 * (W + 1) ^ 4 := by positivity
      linarith
    have hstep1 : (2 + K_cost ^ 3 + K_cost + (4 + 4 * W ^ 2 + W ^ 4) + 100 + 8 + 2 * W ^ 2) * C ^ 2 ≤
        500 * (K_cost + 1) ^ 3 * (W + 1) ^ 4 * (C + 1) ^ 2 :=
      mul_le_mul hsum hC2 (sq_nonneg C) (by positivity)
    have hstep2 : 500 * (K_cost + 1) ^ 3 * (W + 1) ^ 4 * (C + 1) ^ 2 ≤
        500 * (C + 1) ^ 2 * (K_cost + 1) ^ 3 * (W + 1) ^ 4 * (wallChebBase lam + 1) ^ 2 := by
      have := le_mul_of_one_le_right (show 0 ≤ 500 * (C + 1) ^ 2 * (K_cost + 1) ^ 3 * (W + 1) ^ 4 by positivity) hR2
      linarith
    exact hstep1.trans hstep2
  have hcomb : |(∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ) -
        (if k = m then ((k : ℝ) + 1) / 4 else 0)| ≤
      (2 + K_cost ^ 3 + K_cost + (4 + 4 * W ^ 2 + W ^ 4) + 100 + 8 + 2 * W ^ 2) *
        (Mp k * Mp m) * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * μ.real E) := by
    have hnnA : 0 ≤ (D : ℝ) ^ (-(5 / 24 : ℝ)) := by positivity
    have hnnB : 0 ≤ (D : ℝ) ^ 3 * μ.real E := by positivity
    have hnnM : 0 ≤ Mp k * Mp m := by dsimp only [Mp]; positivity
    have hD2B : (D : ℝ) ^ 2 * μ.real E ≤ (D : ℝ) ^ 3 * μ.real E := mul_le_mul_of_nonneg_right hD2_D3 hPr_nn
    have hA1 : 2 * M k * M m * (D : ℝ) ^ (-(5 / 24 : ℝ)) ≤ 2 * (Mp k * Mp m) * (D : ℝ) ^ (-(5 / 24 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMM_le (by norm_num : (0 : ℝ) ≤ 2)) hnnA
      linarith
    have hA2 : K_cost ^ 3 * M k * M m * (D : ℝ) ^ (-(5 / 24 : ℝ)) ≤ K_cost ^ 3 * (Mp k * Mp m) * (D : ℝ) ^ (-(5 / 24 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMM_le (pow_nonneg hKcost.le 3)) hnnA
      linarith
    have hA3 : K_cost * M k * M m * (D : ℝ) ^ (-(5 / 24 : ℝ)) ≤ K_cost * (Mp k * Mp m) * (D : ℝ) ^ (-(5 / 24 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMM_le hKcost.le) hnnA
      linarith
    have hA4 : (4 + 4 * W ^ 2 + W ^ 4) * M k * M m * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 2 * μ.real E) ≤
        (4 + 4 * W ^ 2 + W ^ 4) * (Mp k * Mp m) * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * μ.real E) := by
      have h0 : 0 ≤ 4 + 4 * W ^ 2 + W ^ 4 := by positivity
      have h1 : M k * M m * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 2 * μ.real E) ≤
          (Mp k * Mp m) * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * μ.real E) :=
        mul_le_mul hMM_le (by linarith) (by positivity) hnnM
      have h2 := mul_le_mul_of_nonneg_left h1 h0
      linarith
    have hB1 : 100 * (D : ℝ) ^ 2 * Mp k * Mp m * μ.real E ≤ 100 * (Mp k * Mp m) * ((D : ℝ) ^ 3 * μ.real E) := by
      have h1 := mul_le_mul_of_nonneg_left hD2B (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hnnM)
      linarith
    have hB2 : 8 * M k * M m * (D : ℝ) ^ 2 * μ.real E ≤ 8 * (Mp k * Mp m) * ((D : ℝ) ^ 3 * μ.real E) := by
      have h1 : M k * M m * ((D : ℝ) ^ 2 * μ.real E) ≤ (Mp k * Mp m) * ((D : ℝ) ^ 3 * μ.real E) :=
        mul_le_mul hMM_le hD2B (by positivity) hnnM
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)
      linarith
    have hB3 : 2 * W ^ 2 * M k * M m * (D : ℝ) ^ 2 * μ.real E ≤ 2 * W ^ 2 * (Mp k * Mp m) * ((D : ℝ) ^ 3 * μ.real E) := by
      have h1 : M k * M m * ((D : ℝ) ^ 2 * μ.real E) ≤ (Mp k * Mp m) * ((D : ℝ) ^ 3 * μ.real E) :=
        mul_le_mul hMM_le hD2B (by positivity) hnnM
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * W ^ 2 by positivity)
      linarith
    have hsum_all :
        |(∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ) -
            (if k = m then ((k : ℝ) + 1) / 4 else 0)| ≤
          (2 + K_cost ^ 3 + K_cost + (4 + 4 * W ^ 2 + W ^ 4)) * (Mp k * Mp m) * (D : ℝ) ^ (-(5 / 24 : ℝ)) +
          ((4 + 4 * W ^ 2 + W ^ 4) + 100 + 8 + 2 * W ^ 2) * (Mp k * Mp m) * ((D : ℝ) ^ 3 * μ.real E) := by
      linarith [htot, hterm1, hterm2, hterm3, hmean_prod_bd, hclip_cov_diff, hA1, hA2, hA3, hA4, hB1, hB2, hB3]
    have hextra1 : 0 ≤ (100 + 8 + 2 * W ^ 2) * (Mp k * Mp m) * (D : ℝ) ^ (-(5 / 24 : ℝ)) := by positivity
    have hextra2 : 0 ≤ (2 + K_cost ^ 3 + K_cost) * (Mp k * Mp m) * ((D : ℝ) ^ 3 * μ.real E) := by positivity
    linarith [hsum_all, hextra1, hextra2]
  refine hcomb.trans ?_
  rw [hMp_prod]
  have hfac_nn : 0 ≤ (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 5 * wallChebBase lam ^ (k + m) *
      ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * μ.real E) := by positivity
  calc (2 + K_cost ^ 3 + K_cost + (4 + 4 * W ^ 2 + W ^ 4) + 100 + 8 + 2 * W ^ 2) *
        (C ^ 2 * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 5 * wallChebBase lam ^ (k + m)) *
        ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * μ.real E)
      = ((2 + K_cost ^ 3 + K_cost + (4 + 4 * W ^ 2 + W ^ 4) + 100 + 8 + 2 * W ^ 2) * C ^ 2) *
        ((((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 5 * wallChebBase lam ^ (k + m) *
          ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * μ.real E)) := by simp only [mul_assoc]
    _ ≤ C_cov * ((((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 5 * wallChebBase lam ^ (k + m) *
          ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * μ.real E)) :=
        mul_le_mul_of_nonneg_right hcoeff_bd hfac_nn
    _ = C_cov * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 5 * wallChebBase lam ^ (k + m) *
          ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * μ.real E) := by simp only [mul_assoc]

/-- **Frobenius Convergence of Actual Clipped-Mode Covariance `Σ_D` to `diag((k+1)/4)`**
for ANY growing head `h_i = o(log D_i)`! -/
theorem clippedModeCov_frob_tendsto_zero (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    {D h : ℕ → ℕ} (hDlim : Tendsto D atTop atTop)
    (hsub : Tendsto (fun i => (h i : ℝ) / Real.log (D i : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => Real.sqrt (∑ k : Fin (h i), ∑ m : Fin (h i),
      (clippedModeCov lam (D i) (h i) k m - (if k = m then ((k.val : ℝ) + 1) / 4 else 0)) ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨C_cov, hCcov, hEv⟩ := clippedModeCov_entry_error bey hl
  let D' (n : ℕ) : ℕ := max 2 (D n)
  have hD'eq : ∀ᶠ n in atTop, D' n = D n :=
    (hDlim.eventually_ge_atTop 2).mono fun n hn => max_eq_right hn
  have hD'lim : Tendsto D' atTop atTop := by
    rw [tendsto_atTop_atTop] at hDlim ⊢
    intro b; obtain ⟨N, hN⟩ := hDlim b
    exact ⟨N, fun n hn => (hN n hn).trans (le_max_right _ _)⟩
  obtain ⟨cRig, hcRig, hTail⟩ := ranked_tail_param bey hl (by norm_num : (0 : ℝ) < 1 / 24)
    (by norm_num : (1 / 24 : ℝ) < 1 / 2) D' (fun n => le_max_left 2 (D n)) hD'lim
  have hR1 : 1 ≤ wallChebBase lam ^ 2 := one_le_pow₀ (wallChebBase_gt_one hl).le
  have hpow_lim := sublog_exp_mul_rpow_tendsto_zero hDlim hsub hR1 (by norm_num : (0 : ℝ) < 5 / 24) 11
  have hexp_lim : Tendsto (fun i =>
      (((h i : ℝ) + 1) ^ 11) * (wallChebBase lam ^ 2) ^ (h i) *
        (2 * ((D' i : ℝ) ^ (4 : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)))) atTop (𝓝 0) := by
    -- Split `((h+1)^11 R^{2h} D^{-1}) * (2 D^5 exp(-D^c))` -> `0 * 0 = 0`!
    have hA := sublog_exp_mul_rpow_tendsto_zero hDlim hsub hR1 zero_lt_one 11
    have hB : Tendsto (fun i => 2 * ((D' i : ℝ) ^ (5 : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig))) atTop (𝓝 0) := by
      simpa [mul_zero] using (ward_rank_exponential_tail_tendsto hcRig 5 hD'lim).const_mul 2
    have hAB : Tendsto (fun i =>
        ((((h i : ℝ) + 1) ^ 11) * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (-1 : ℝ)) *
        (2 * ((D' i : ℝ) ^ (5 : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)))) atTop (𝓝 0) := by
      simpa [mul_zero] using hA.mul hB
    refine hAB.congr' ?_
    filter_upwards [hD'eq, hDlim.eventually_ge_atTop 2] with i heq hD2
    have hD0 : (0 : ℝ) < D i := by positivity
    rw [heq]
    have h1 : (D i : ℝ) ^ (-1 : ℝ) * (D i : ℝ) ^ (5 : ℝ) = (D i : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_add hD0]; congr 1; norm_num
    linear_combination (((h i : ℝ) + 1) ^ 11 * (wallChebBase lam ^ 2) ^ h i * 2 * Real.exp (-(D i : ℝ) ^ cRig)) * h1
  have hRHS_lim : Tendsto (fun i =>
      C_cov * ((((h i : ℝ) + 1) ^ 11) * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (-(5 / 24 : ℝ)) +
        (((h i : ℝ) + 1) ^ 11) * (wallChebBase lam ^ 2) ^ (h i) *
          (2 * ((D' i : ℝ) ^ (4 : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig))))) atTop (𝓝 0) := by
    simpa [add_zero, mul_zero] using (hpow_lim.add hexp_lim).const_mul C_cov
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hRHS_lim
  filter_upwards [hDlim.eventually hEv, hTail, hD'eq] with i ⟨hD2, _, _, herr⟩ htail heq
  have hD0 : (0 : ℝ) < D i := by positivity
  have hPr : (law lam (D i)).real (rare hl (D i)) ≤ 2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)) := by
    rw [rare_eq_rareParam hl (D i), ← heq]; exact htail
  have hD3Pr : (D i : ℝ) ^ 3 * (law lam (D i)).real (rare hl (D i)) ≤
      2 * ((D' i : ℝ) ^ (4 : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)) := by
    have h4 : (D i : ℝ) ^ 3 * (D' i : ℝ) = (D' i : ℝ) ^ (4 : ℝ) := by
      rw [heq, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    calc (D i : ℝ) ^ 3 * (law lam (D i)).real (rare hl (D i))
        ≤ (D i : ℝ) ^ 3 * (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig))) :=
          mul_le_mul_of_nonneg_left hPr (by positivity)
      _ = 2 * (((D i : ℝ) ^ 3 * (D' i : ℝ)) * Real.exp (-(D' i : ℝ) ^ cRig)) := by ring
      _ = 2 * ((D' i : ℝ) ^ (4 : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)) := by rw [h4]
  let B : ℝ := C_cov * ((h i : ℝ) + 1) ^ 10 * (wallChebBase lam ^ 2) ^ (h i) *
      ((D i : ℝ) ^ (-(5 / 24 : ℝ)) + 2 * ((D' i : ℝ) ^ (4 : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)))
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hentry : ∀ k m : Fin (h i),
      |clippedModeCov lam (D i) (h i) k m - (if k = m then ((k.val : ℝ) + 1) / 4 else 0)| ≤ B := fun k m => by
    have h1 := herr k.val m.val
    have hiff : (k = m) ↔ (k.val = m.val) := Fin.ext_iff
    have hite_eq : (if k = m then ((k.val : ℝ) + 1) / 4 else 0) = (if k.val = m.val then ((k.val : ℝ) + 1) / 4 else 0) := by
      by_cases hkm : k = m
      · rw [if_pos hkm, if_pos (hiff.mp hkm)]
      · rw [if_neg hkm, if_neg (mt hiff.mpr hkm)]
    rw [hite_eq]
    refine h1.trans ?_
    have hk : (k.val : ℝ) + 1 ≤ (h i : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ k.isLt.le
    have hm : (m.val : ℝ) + 1 ≤ (h i : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ m.isLt.le
    have hkm5 : (((k.val : ℝ) + 1) * ((m.val : ℝ) + 1)) ^ 5 ≤ ((h i : ℝ) + 1) ^ 10 := by
      calc (((k.val : ℝ) + 1) * ((m.val : ℝ) + 1)) ^ 5
          ≤ (((h i : ℝ) + 1) * ((h i : ℝ) + 1)) ^ 5 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul hk hm (by positivity) (by positivity)) 5
        _ = ((h i : ℝ) + 1) ^ 10 := by ring
    have hRpow : wallChebBase lam ^ (k.val + m.val) ≤ (wallChebBase lam ^ 2) ^ (h i) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (wallChebBase_gt_one hl).le (by omega)
    have hRb0 : 0 ≤ wallChebBase lam := zero_le_one.trans (wallChebBase_gt_one hl).le
    dsimp only [B]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hkm5 hCcov.le) hRpow (by positivity) (by positivity))
      (add_le_add le_rfl hD3Pr) (by positivity) (by positivity)
  have hsum_le : (∑ k : Fin (h i), ∑ m : Fin (h i),
      (clippedModeCov lam (D i) (h i) k m - (if k = m then ((k.val : ℝ) + 1) / 4 else 0)) ^ 2) ≤
      (((h i : ℝ) + 1) * B) ^ 2 := by
    calc ∑ k : Fin (h i), ∑ m : Fin (h i),
          (clippedModeCov lam (D i) (h i) k m - (if k = m then ((k.val : ℝ) + 1) / 4 else 0)) ^ 2
        ≤ ∑ _k : Fin (h i), ∑ _m : Fin (h i), B ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hentry k m) 2
      _ = ((h i : ℝ) * B) ^ 2 := by simp; ring
      _ ≤ (((h i : ℝ) + 1) * B) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hB_nn) 2
  refine (Real.sqrt_le_sqrt hsum_le).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  dsimp only [B]; ring_nf; exact le_rfl

/-- **Uniform Positive-Definite Lower Bound `λ_min(Σ_D) ≥ 1/8`:**
eventually for all `v : Fin (h i) → ℝ`, `vᵀ Σ_D v ≥ (1/8) ‖v‖₂²`. -/
theorem clippedModeCov_posDef_eventually (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    {D h : ℕ → ℕ} (hDlim : Tendsto D atTop atTop)
    (hsub : Tendsto (fun i => (h i : ℝ) / Real.log (D i : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      2 ≤ D i ∧
      ∀ v : Fin (h i) → ℝ,
        (1 / 8 : ℝ) * ∑ k : Fin (h i), (v k) ^ 2 ≤
          ∑ k : Fin (h i), ∑ m : Fin (h i), v k * clippedModeCov lam (D i) (h i) k m * v m := by
  have hfrob := clippedModeCov_frob_tendsto_zero bey hl hDlim hsub
  filter_upwards [hDlim.eventually_ge_atTop 2,
    hfrob.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with i hD2 hfr
  refine ⟨hD2, fun v => ?_⟩
  let E : Matrix (Fin (h i)) (Fin (h i)) ℝ :=
    fun k m => clippedModeCov lam (D i) (h i) k m - (if k = m then ((k.val : ℝ) + 1) / 4 else 0)
  have hdiag : (1 / 4 : ℝ) * ∑ k : Fin (h i), (v k) ^ 2 ≤
      ∑ k : Fin (h i), ∑ m : Fin (h i), v k * (if k = m then ((k.val : ℝ) + 1) / 4 else 0) * v m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hinner : (∑ m : Fin (h i), v k * (if k = m then ((k.val : ℝ) + 1) / 4 else 0) * v m) =
        (((k.val : ℝ) + 1) / 4) * (v k) ^ 2 := by
      have hite : ∀ m : Fin (h i), v k * (if k = m then ((k.val : ℝ) + 1) / 4 else 0) * v m =
          if m = k then (((k.val : ℝ) + 1) / 4) * (v k) ^ 2 else 0 := fun m => by
        by_cases hmk : m = k
        · subst hmk; simp [sq]; ring
        · rw [if_neg hmk, if_neg (Ne.symm hmk)]; simp
      simp_rw [hite]; simp
    rw [hinner]
    have hk : (1 / 4 : ℝ) ≤ ((k.val : ℝ) + 1) / 4 := by
      have : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      linarith
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have herr : |∑ k : Fin (h i), ∑ m : Fin (h i), v k * E k m * v m| ≤
      (1 / 8 : ℝ) * ∑ k : Fin (h i), (v k) ^ 2 := by
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (h i) × Fin (h i)))
      (fun p => E p.1 p.2) (fun p => v p.1 * v p.2)
    have hsum_eq : (∑ p : Fin (h i) × Fin (h i), E p.1 p.2 * (v p.1 * v p.2)) =
        ∑ k : Fin (h i), ∑ m : Fin (h i), v k * E k m * v m := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
    have hv_eq : (∑ p : Fin (h i) × Fin (h i), (v p.1 * v p.2) ^ 2) =
        (∑ k : Fin (h i), (v k) ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hE_eq : (∑ p : Fin (h i) × Fin (h i), (E p.1 p.2) ^ 2) =
        ∑ k : Fin (h i), ∑ m : Fin (h i), (E k m) ^ 2 := Fintype.sum_prod_type _
    rw [hsum_eq, hv_eq, hE_eq] at hcs1
    have hE_le : (∑ k : Fin (h i), ∑ m : Fin (h i), (E k m) ^ 2) ≤ (1 / 8 : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfr 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    have hsq_le : |∑ k : Fin (h i), ∑ m : Fin (h i), v k * E k m * v m| ^ 2 ≤
        ((1 / 8 : ℝ) * ∑ k : Fin (h i), (v k) ^ 2) ^ 2 := by
      rw [sq_abs, mul_pow]
      exact hcs1.trans (mul_le_mul_of_nonneg_right hE_le (sq_nonneg _))
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).mp hsq_le
  have hsplit : (∑ k : Fin (h i), ∑ m : Fin (h i), v k * clippedModeCov lam (D i) (h i) k m * v m) =
      (∑ k : Fin (h i), ∑ m : Fin (h i), v k * (if k = m then ((k.val : ℝ) + 1) / 4 else 0) * v m) +
      (∑ k : Fin (h i), ∑ m : Fin (h i), v k * E k m * v m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by dsimp only [E]; ring
  linarith [(abs_le.mp herr).1]

/-! ### Section 5: Exact Symmetric Inverse Square Root `Σ_D^{-1/2}`, Whitened Modes `Y`, `Z = (1, Y)`,
Deterministic `D^{1/8+o(1)}` Bound, Subpower Moments, and Growing-Head Operator Decorrelation -/

section ExactWhitening

/-- Exact symmetric inverse square root `Σ_D^{-1/2}` defined via the spectral theorem on
the actual finite-`D` clipped-mode covariance matrix `clippedModeCov lam D h`. -/
def whiteningMat (lam : ℝ) (D h : ℕ) : Matrix (Fin h) (Fin h) ℝ :=
  let hA := clippedModeCov_isHermitian lam D h
  let U : Matrix (Fin h) (Fin h) ℝ := hA.eigenvectorUnitary
  U * Matrix.diagonal (fun i => if 0 < hA.eigenvalues i then (Real.sqrt (hA.eigenvalues i))⁻¹ else 0) * Uᵀ

theorem whiteningMat_transpose (lam : ℝ) (D h : ℕ) :
    (whiteningMat lam D h)ᵀ = whiteningMat lam D h := by
  unfold whiteningMat
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Exact spectral properties of `whiteningMat` whenever `Σ_D ≥ c I` (`0 < c`):
`Σ_D^{-1/2} Σ_D Σ_D^{-1/2} = I` and `‖Σ_D^{-1/2} v‖₂² ≤ c⁻¹ ‖v‖₂²`. -/
theorem whiteningMat_spec {lam c : ℝ} (hc : 0 < c) (D h : ℕ)
    (hpd : ∀ v : Fin h → ℝ, c * ∑ k : Fin h, (v k) ^ 2 ≤
      ∑ k : Fin h, ∑ m : Fin h, v k * clippedModeCov lam D h k m * v m) :
    whiteningMat lam D h * clippedModeCov lam D h * whiteningMat lam D h = 1 ∧
    ∀ v : Fin h → ℝ,
      ∑ k : Fin h, (∑ m : Fin h, whiteningMat lam D h k m * v m) ^ 2 ≤ c⁻¹ * ∑ k : Fin h, (v k) ^ 2 := by
  let hA := clippedModeCov_isHermitian lam D h
  let U : Matrix (Fin h) (Fin h) ℝ := hA.eigenvectorUnitary
  let ev := hA.eigenvalues
  have hU1 : U * Uᵀ = 1 := by
    have h1 : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hU2 : Uᵀ * U = 1 := by
    have h2 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h2
  have hspec : clippedModeCov lam D h = U * Matrix.diagonal ev * Uᵀ := by
    have h3 := hA.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h3
  have hev_ge : ∀ i : Fin h, c ≤ ev i := fun i => by
    let v : Fin h → ℝ := (hA.eigenvectorBasis i).ofLp
    have hv_norm : ∑ k : Fin h, (v k) ^ 2 = 1 := by
      have hn : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = ∑ k : Fin h, (v k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ => by simp [v]
      rw [hn, one_pow] at hsq; exact hsq.symm
    have heq : ev i = ∑ k : Fin h, ∑ m : Fin h, v k * clippedModeCov lam D h k m * v m := by
      have h1 := hA.eigenvalues_eq i
      simp only [RCLike.re_to_real, star_trivial, dotProduct, Matrix.mulVec] at h1
      dsimp only [ev]
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hlow := hpd v
    rw [hv_norm, mul_one, ← heq] at hlow
    exact hlow
  let d : Fin h → ℝ := fun i => (Real.sqrt (ev i))⁻¹
  have hW_eq : whiteningMat lam D h = U * Matrix.diagonal d * Uᵀ := by
    unfold whiteningMat
    dsimp only
    congr 1; congr 1; congr 1; funext i
    change (if 0 < ev i then (Real.sqrt (ev i))⁻¹ else 0) = (Real.sqrt (ev i))⁻¹
    split_ifs with hpos
    · rfl
    · exfalso; exact hpos (lt_of_lt_of_le hc (hev_ge i))
  constructor
  · rw [hW_eq, hspec]
    have hmid : (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal ev * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) =
        U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hU2, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hd1 : Matrix.diagonal (fun i => d i * ev i * d i) = (1 : Matrix (Fin h) (Fin h) ℝ) := by
      rw [← Matrix.diagonal_one]
      congr 1; funext i
      have hpos : 0 < ev i := lt_of_lt_of_le hc (hev_ge i)
      dsimp only [d]
      have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]; exact (Real.sq_sqrt hpos.le).symm
    rw [hd1, Matrix.mul_one, hU1]
  · intro v
    have horth : ∀ (M : Matrix (Fin h) (Fin h) ℝ) (x : Fin h → ℝ), Mᵀ * M = 1 →
        ∑ k : Fin h, (M.mulVec x k) ^ 2 = ∑ k : Fin h, (x k) ^ 2 := fun M x hM => by
      have h1 : (M.mulVec x) ⬝ᵥ (M.mulVec x) = x ⬝ᵥ ((Mᵀ * M).mulVec x) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
      rw [hM, Matrix.one_mulVec] at h1
      simpa only [dotProduct, sq] using h1
    let w : Fin h → ℝ := Uᵀ.mulVec v
    have hw_norm : ∑ k : Fin h, (w k) ^ 2 = ∑ k : Fin h, (v k) ^ 2 := by
      refine horth Uᵀ v ?_; rwa [Matrix.transpose_transpose]
    have hWv : (fun k => ∑ m : Fin h, whiteningMat lam D h k m * v m) = U.mulVec (fun k => d k * w k) := by
      change whiteningMat lam D h *ᵥ v = _
      rw [hW_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; ext k; simp [Matrix.mulVec_diagonal, w]
    change ∑ k : Fin h, ((fun k => ∑ m : Fin h, whiteningMat lam D h k m * v m) k) ^ 2 ≤ _
    rw [hWv, horth U _ hU2]
    calc ∑ k : Fin h, (d k * w k) ^ 2
        = ∑ k : Fin h, (ev k)⁻¹ * (w k) ^ 2 := Finset.sum_congr rfl fun k _ => by
          dsimp only [d]
          rw [mul_pow, inv_pow, Real.sq_sqrt (lt_of_lt_of_le hc (hev_ge k)).le]
      _ ≤ ∑ k : Fin h, c⁻¹ * (w k) ^ 2 := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right ((inv_le_inv₀ (lt_of_lt_of_le hc (hev_ge k)) hc).mpr (hev_ge k)) (sq_nonneg _)
      _ = c⁻¹ * ∑ k : Fin h, (w k) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = c⁻¹ * ∑ k : Fin h, (v k) ^ 2 := by rw [hw_norm]

/-- Actual whitened clipped scalar modes `Y_k(X) = (Σ_D^{-1/2} U(X))_k`. -/
def whitenedMode (lam : ℝ) (D h : ℕ) (X : Fin D → ℝ) (k : Fin h) : ℝ :=
  ∑ m : Fin h, whiteningMat lam D h k m * centeredClippedMode lam D m.val X

/-- Augmented whitened scalar vector `Z(X) = (1, Y(X)) ∈ ℝ^{h+1}` (M4B.3 §6 / M4B.4). -/
def whitenedAug (lam : ℝ) (D h : ℕ) (X : Fin D → ℝ) : Fin (h + 1) → ℝ :=
  Fin.cons 1 (whitenedMode lam D h X)

theorem whitenedMode_cont (lam : ℝ) (D h : ℕ) (k : Fin h) :
    Continuous (fun X : Fin D → ℝ => whitenedMode lam D h X k) :=
  continuous_finset_sum _ fun m _ => continuous_const.mul (centeredClippedMode_cont lam D m.val)

theorem whitenedAug_cont (lam : ℝ) (D h : ℕ) (a : Fin (h + 1)) :
    Continuous (fun X : Fin D → ℝ => whitenedAug lam D h X a) := by
  refine Fin.cases ?_ ?_ a
  · simpa [whitenedAug] using continuous_const
  · intro k; simpa [whitenedAug] using whitenedMode_cont lam D h k

theorem whitenedMode_mean_zero {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 2 ≤ D) (h : ℕ) (k : Fin h) :
    (∫ X, whitenedMode lam D h X k ∂law lam D) = 0 := by
  unfold whitenedMode
  rw [integral_finset_sum _ fun m _ => (wall_int hl hD (centeredClippedMode_cont lam D m.val)).const_mul _]
  exact Finset.sum_eq_zero fun m _ => by
    rw [integral_const_mul, centeredClippedMode_mean_zero hl hD m.val, mul_zero]

/-- **Exact Orthonormality of `Z = (1, Y)` on the Literal Law `law lam D`:**
whenever `Σ_D ≥ c I` (`c > 0`), `E[Z_a Z_b] = δ_{ab}` EXACTLY! -/
theorem whitenedAug_orthonormal {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c) {D : ℕ} (hD : 2 ≤ D) (h : ℕ)
    (hpd : ∀ v : Fin h → ℝ, c * ∑ k : Fin h, (v k) ^ 2 ≤
      ∑ k : Fin h, ∑ m : Fin h, v k * clippedModeCov lam D h k m * v m)
    (a b : Fin (h + 1)) :
    (∫ X, whitenedAug lam D h X a * whitenedAug lam D h X b ∂law lam D) =
      if a = b then 1 else 0 := by
  haveI := probability hl hD
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · simp [whitenedAug]
    · simp only [whitenedAug, Fin.cons_zero, Fin.cons_succ, one_mul, (Fin.succ_ne_zero j).symm, ↓reduceIte]
      exact whitenedMode_mean_zero hl hD h j
  · refine Fin.cases ?_ (fun j => ?_) b
    · simp only [whitenedAug, Fin.cons_succ, Fin.cons_zero, mul_one, Fin.succ_ne_zero, ↓reduceIte]
      exact whitenedMode_mean_zero hl hD h i
    · simp only [whitenedAug, Fin.cons_succ, Fin.succ_inj]
      have hspec := (whiteningMat_spec hc D h hpd).1
      have hpt : ∀ X : Fin D → ℝ, whitenedMode lam D h X i * whitenedMode lam D h X j =
          ∑ p : Fin h, ∑ q : Fin h,
            whiteningMat lam D h i p * whiteningMat lam D h j q *
              (centeredClippedMode lam D p.val X * centeredClippedMode lam D q.val X) := fun X => by
        unfold whitenedMode
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hpt]
      rw [integral_finset_sum _ fun p _ =>
        integrable_finset_sum _ fun q _ =>
          (wall_int hl hD ((centeredClippedMode_cont lam D p.val).mul (centeredClippedMode_cont lam D q.val))).const_mul _]
      have heq : (∑ p : Fin h, ∫ X, ∑ q : Fin h,
            whiteningMat lam D h i p * whiteningMat lam D h j q *
              (centeredClippedMode lam D p.val X * centeredClippedMode lam D q.val X) ∂law lam D) =
          (whiteningMat lam D h * clippedModeCov lam D h * whiteningMat lam D h) i j := by
        have hstep : ∀ p : Fin h, (∫ X, ∑ q : Fin h,
              whiteningMat lam D h i p * whiteningMat lam D h j q *
                (centeredClippedMode lam D p.val X * centeredClippedMode lam D q.val X) ∂law lam D) =
            ∑ q : Fin h, whiteningMat lam D h i p * clippedModeCov lam D h p q * whiteningMat lam D h q j := fun p => by
          rw [integral_finset_sum _ fun q _ =>
            (wall_int hl hD ((centeredClippedMode_cont lam D p.val).mul (centeredClippedMode_cont lam D q.val))).const_mul _]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [integral_const_mul, ← clippedModeCov,
            show whiteningMat lam D h j q = whiteningMat lam D h q j by
              simpa [Matrix.transpose_apply] using congrFun (congrFun (whiteningMat_transpose lam D h).symm j) q]
          ring
        simp_rw [hstep]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [heq, hspec, Matrix.one_apply]

/-- **Deterministic `D^{1/8 + o(1)}` Uniform Sup Bound on `‖Z(X)‖₂`:**
for EVERY `ε > 0`, eventually `‖Z(X)‖₂ ≤ D^{1/8 + ε}` for EVERY `X : Fin D → ℝ`! -/
theorem whitenedAug_sup_bound (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    {D h : ℕ → ℕ} (hDlim : Tendsto D atTop atTop)
    (hsub : Tendsto (fun i => (h i : ℝ) / Real.log (D i : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ X : Fin (D i) → ℝ,
      Real.sqrt (∑ a : Fin (h i + 1), (whitenedAug lam (D i) (h i) X a) ^ 2) ≤
        (D i : ℝ) ^ ((1 / 8 : ℝ) + ε) := by
  obtain ⟨C, hC, hpkg⟩ := traceMode_growth_package bey hl
  have hRb0 : 0 ≤ wallChebBase lam := zero_le_one.trans (wallChebBase_gt_one hl).le
  have hpd_ev := clippedModeCov_posDef_eventually bey hl hDlim hsub
  have hR1 : 1 ≤ wallChebBase lam ^ 2 := one_le_pow₀ (wallChebBase_gt_one hl).le
  have hsmall := sublog_exp_mul_rpow_tendsto_zero hDlim hsub hR1 (by linarith : 0 < 2 * ε) 9
  have hD_eps : Tendsto (fun i => (D i : ℝ) ^ (-(2 * ε))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * ε)).comp (tendsto_natCast_atTop_atTop.comp hDlim)
  let K0 : ℝ := 32 * C ^ 2 + 1
  filter_upwards [hpd_ev, hDlim.eventually_ge_atTop 2,
    hsmall.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / (2 * K0) by positivity)),
    hD_eps.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i ⟨hD2, hpd⟩ _ hsm hde X
  have hD0 : (0 : ℝ) < D i := by positivity
  have hspec := (whiteningMat_spec (by norm_num : (0 : ℝ) < 1 / 8) (D i) (h i) hpd).2
  have hY_sq : (∑ k : Fin (h i), (whitenedMode lam (D i) (h i) X k) ^ 2) ≤
      32 * C ^ 2 * ((h i : ℝ) + 1) ^ 9 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := hspec (fun m => centeredClippedMode lam (D i) m.val X)
    have hinv : ((1 / 8 : ℝ))⁻¹ = 8 := by norm_num
    rw [hinv] at h1
    have hU_each : ∀ m : Fin (h i), (centeredClippedMode lam (D i) m.val X) ^ 2 ≤
        4 * C ^ 2 * ((h i : ℝ) + 1) ^ 8 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ) := fun m => by
      have hcb := centeredClippedMode_abs_le hl hD2 m.val X
      have hth : 2 * threshold lam (D i) m.val ≤
          2 * C * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ (1 / 8 : ℝ) := by
        unfold threshold
        have hcp := (hpkg m.val).1
        have hm : (m.val : ℝ) + 1 ≤ (h i : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ m.isLt.le
        have hRpow : wallChebBase lam ^ m.val ≤ wallChebBase lam ^ (h i) :=
          pow_le_pow_right₀ (wallChebBase_gt_one hl).le m.isLt.le
        have h4 : ((m.val : ℝ) + 1) ^ 2 * ((m.val : ℝ) + 1) ^ 2 ≤ ((h i : ℝ) + 1) ^ 4 := by
          calc ((m.val : ℝ) + 1) ^ 2 * ((m.val : ℝ) + 1) ^ 2 = ((m.val : ℝ) + 1) ^ 4 := by ring
            _ ≤ ((h i : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hm 4
        calc 2 * ((D i : ℝ) ^ (1 / 8 : ℝ) * ((m.val : ℝ) + 1) ^ 2 * bohrWardModeClipPrice lam m.val)
            ≤ 2 * ((D i : ℝ) ^ (1 / 8 : ℝ) * ((m.val : ℝ) + 1) ^ 2 * (C * ((m.val : ℝ) + 1) ^ 2 * wallChebBase lam ^ m.val)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcp (by positivity)) (by norm_num)
          _ = 2 * C * (((m.val : ℝ) + 1) ^ 2 * ((m.val : ℝ) + 1) ^ 2) * wallChebBase lam ^ m.val * (D i : ℝ) ^ (1 / 8 : ℝ) := by ring
          _ ≤ 2 * C * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ (1 / 8 : ℝ) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) hRpow (by positivity) (by positivity))
                (by positivity)
      rw [← sq_abs]
      calc |centeredClippedMode lam (D i) m.val X| ^ 2
          ≤ (2 * C * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hcb.trans hth) 2
        _ = 4 * C ^ 2 * ((h i : ℝ) + 1) ^ 8 * (wallChebBase lam ^ 2) ^ (h i) * ((D i : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
            rw [← pow_mul, mul_comm 2 (h i), pow_mul]; ring
        _ = 4 * C ^ 2 * ((h i : ℝ) + 1) ^ 8 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul_natCast hD0.le]; congr 2; norm_num
    have hsum : (∑ m : Fin (h i), (centeredClippedMode lam (D i) m.val X) ^ 2) ≤
        4 * C ^ 2 * ((h i : ℝ) + 1) ^ 9 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ) := by
      calc ∑ m : Fin (h i), (centeredClippedMode lam (D i) m.val X) ^ 2
          ≤ ∑ _m : Fin (h i), (4 * C ^ 2 * ((h i : ℝ) + 1) ^ 8 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ)) :=
            Finset.sum_le_sum fun m _ => hU_each m
        _ = (h i : ℝ) * (4 * C ^ 2 * ((h i : ℝ) + 1) ^ 8 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ)) := by simp
        _ ≤ ((h i : ℝ) + 1) * (4 * C ^ 2 * ((h i : ℝ) + 1) ^ 8 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * C ^ 2 * ((h i : ℝ) + 1) ^ 9 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ) := by ring
    exact h1.trans (by linarith)
  have hZ_sq : (∑ a : Fin (h i + 1), (whitenedAug lam (D i) (h i) X a) ^ 2) ≤
      (D i : ℝ) ^ (1 / 4 + 2 * ε) := by
    rw [Fin.sum_univ_succ]
    simp only [whitenedAug, Fin.cons_zero, Fin.cons_succ, one_pow]
    have hA : (1 : ℝ) ≤ (1 / 2 : ℝ) * (D i : ℝ) ^ (1 / 4 + 2 * ε) := by
      have h1 : (D i : ℝ) ^ (-(2 * ε)) ≤ 1 / 2 := hde
      have h2 : 2 ≤ (D i : ℝ) ^ (2 * ε) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hD0 (2 * ε)).le
        rw [← Real.rpow_add hD0, add_neg_cancel, Real.rpow_zero] at hmul
        linarith
      have h3 : (D i : ℝ) ^ (2 * ε) ≤ (D i : ℝ) ^ (1 / 4 + 2 * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ D i)) (by linarith)
      linarith
    have hB : 32 * C ^ 2 * ((h i : ℝ) + 1) ^ 9 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ) ≤
        (1 / 2 : ℝ) * (D i : ℝ) ^ (1 / 4 + 2 * ε) := by
      have hsm' : K0 * (((h i : ℝ) + 1) ^ 9 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (-(2 * ε))) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hsm (show 0 ≤ K0 by dsimp only [K0]; positivity)
        have hK0ne : K0 ≠ 0 := by dsimp only [K0]; positivity
        have hK0eq : K0 * (1 / (2 * K0)) = 1 / 2 := by field_simp [hK0ne]
        rwa [hK0eq] at this
      have hmul := mul_le_mul_of_nonneg_right hsm' (Real.rpow_pos_of_pos hD0 (1 / 4 + 2 * ε)).le
      have hexp : (D i : ℝ) ^ (-(2 * ε)) * (D i : ℝ) ^ (1 / 4 + 2 * ε) = (D i : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hD0]; congr 1; ring
      have h32 : 32 * C ^ 2 ≤ K0 := by dsimp only [K0]; linarith
      calc 32 * C ^ 2 * ((h i : ℝ) + 1) ^ 9 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ)
          ≤ K0 * ((h i : ℝ) + 1) ^ 9 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (1 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 (by positivity)) (by positivity)) (by positivity)
        _ = K0 * (((h i : ℝ) + 1) ^ 9 * (wallChebBase lam ^ 2) ^ (h i) * (D i : ℝ) ^ (-(2 * ε))) *
              (D i : ℝ) ^ (1 / 4 + 2 * ε) := by
            rw [← hexp]; ring
        _ ≤ (1 / 2 : ℝ) * (D i : ℝ) ^ (1 / 4 + 2 * ε) := hmul
    linarith
  refine (Real.sqrt_le_sqrt hZ_sq).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD0.le]
  congr 1; ring

/-- **Subpower Fixed `L^p` Moments of `‖Z‖₂` (M4B.3 §6):**
for EVERY fixed `p : ℕ` and EVERY `ε > 0`, `D^{-ε} E[‖Z‖₂^p] → 0`! -/
theorem whitenedAug_moment_subpower (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    {D h : ℕ → ℕ} (hDlim : Tendsto D atTop atTop)
    (hsub : Tendsto (fun i => (h i : ℝ) / Real.log (D i : ℝ)) atTop (𝓝 0))
    (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => (D i : ℝ) ^ (-ε) *
      ∫ X, (Real.sqrt (∑ a : Fin (h i + 1), (whitenedAug lam (D i) (h i) X a) ^ 2)) ^ p ∂law lam (D i))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hpkg⟩ := traceMode_growth_package bey hl
  have hRb0 : 0 ≤ wallChebBase lam := zero_le_one.trans (wallChebBase_gt_one hl).le
  obtain ⟨C_cov, hCcov, hEvCov⟩ := clippedModeCov_entry_error bey hl
  have hpd_ev := clippedModeCov_posDef_eventually bey hl hDlim hsub
  have hsup_ev := whitenedAug_sup_bound bey hl hDlim hsub (by norm_num : (0 : ℝ) < 1 / 8)
  -- Choose parametric rigidity exponent `δ := min (1/24) (ε / (2 * (p + 1)))`!
  let δ : ℝ := min (1 / 24 : ℝ) (ε / (2 * ((p : ℝ) + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ24 : δ ≤ 1 / 24 := min_le_left _ _
  have hδlt : δ < 1 / 2 := lt_of_le_of_lt hδ24 (by norm_num)
  have hpδ : (p : ℝ) * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * ((p : ℝ) + 1)) := min_le_right _ _
    have h2 : (p : ℝ) ≤ (p : ℝ) + 1 := by linarith
    calc (p : ℝ) * δ ≤ ((p : ℝ) + 1) * (ε / (2 * ((p : ℝ) + 1))) :=
          mul_le_mul h2 h1 hδ0.le (by positivity)
      _ = ε / 2 := by field_simp [show (p : ℝ) + 1 ≠ 0 by positivity]
  let D' (n : ℕ) : ℕ := max 2 (D n)
  have hD'eq : ∀ᶠ n in atTop, D' n = D n :=
    (hDlim.eventually_ge_atTop 2).mono fun n hn => max_eq_right hn
  have hD'lim : Tendsto D' atTop atTop := by
    rw [tendsto_atTop_atTop] at hDlim ⊢
    intro b; obtain ⟨N, hN⟩ := hDlim b
    exact ⟨N, fun n hn => (hN n hn).trans (le_max_right _ _)⟩
  obtain ⟨cRig, hcRig, hTailδ⟩ := ranked_tail_param bey hl hδ0 hδlt D' (fun _ => le_max_left 2 _) hD'lim
  let a := bohrRawRadius lam
  let K_cost := Real.sqrt (12 + 8 * a ^ 2)
  have hKcost : 0 < K_cost := Real.sqrt_pos.mpr (by positivity)
  let K_good : ℝ := (1 + 2 * Real.sqrt 2 * (K_cost + 4) * (C + C_cov + 1)) ^ p
  have hR1 : 1 ≤ wallChebBase lam ^ p := one_le_pow₀ (wallChebBase_gt_one hl).le
  have hgood_lim : Tendsto (fun i =>
      K_good * ((((h i : ℝ) + 1) ^ (5 * p)) * (wallChebBase lam ^ p) ^ (h i) * (D i : ℝ) ^ (-(ε / 2))))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      (sublog_exp_mul_rpow_tendsto_zero hDlim hsub hR1 (by positivity : 0 < ε / 2) (5 * p)).const_mul K_good
  have hbad_lim : Tendsto (fun i =>
      2 * ((D' i : ℝ) ^ ((p : ℝ) / 4 + 1) * Real.exp (-(D' i : ℝ) ^ cRig))) atTop (𝓝 0) := by
    simpa [mul_zero] using (ward_rank_exponential_tail_tendsto hcRig ((p : ℝ) / 4 + 1) hD'lim).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun i => by
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => pow_nonneg (Real.sqrt_nonneg _) _)) ?_
    (by simpa [add_zero] using hgood_lim.add hbad_lim)
  -- Also get `Pr(rare hl D) ≤ D^{-1}` eventually so `|E[traceGap_m]|` and `|E[clipped_m]|` are `O(M_m)`!
  obtain ⟨c24, hc24, hTail24⟩ := ranked_tail_param bey hl (by norm_num : (0 : ℝ) < 1 / 24)
    (by norm_num : (1 / 24 : ℝ) < 1 / 2) D' (fun _ => le_max_left 2 _) hD'lim
  have htail24_lim : Tendsto (fun i => 2 * ((D' i : ℝ) ^ (2 : ℝ) * Real.exp (-(D' i : ℝ) ^ c24))) atTop (𝓝 0) := by
    simpa [mul_zero] using (ward_rank_exponential_tail_tendsto hc24 2 hD'lim).const_mul 2
  filter_upwards [hpd_ev, hDlim.eventually hEvCov, hsup_ev, hTailδ, hTail24, hD'eq,
    htail24_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
    i ⟨hD2, hpd⟩ ⟨_, hnoop, hmean_sharp, _⟩ hsup htailδ htail24 heq ht24_1
  haveI := probability hl hD2
  have hDpos : 0 < D i := by omega
  have hD0 : (0 : ℝ) < D i := by positivity
  have hDR1 : (1 : ℝ) ≤ D i := by exact_mod_cast hDpos
  let μ := law lam (D i)
  let Eδ := rareParam hl δ (D i)
  have hEδm : MeasurableSet Eδ := measurable_rareParam hl δ (D i)
  have hrare_sub : rare hl (D i) ⊆ Eδ := fun X ⟨j, hj⟩ => ⟨j, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hDR1 (by linarith)) (by positivity)) hj⟩
  have hPr24_D : (D i : ℝ) * μ.real (rare hl (D i)) ≤ 1 := by
    have h1 : μ.real (rare hl (D i)) ≤ 2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ c24)) := by
      have ht : (law lam (D' i)).real (rareParam hl (1 / 24) (D' i)) ≤
          2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ c24)) := htail24
      rw [heq] at ht
      simpa only [μ, rare_eq_rareParam hl (D i)] using ht
    have ht24_1' : 2 * (((D i : ℝ) ^ (2 : ℝ)) * Real.exp (-(D i : ℝ) ^ c24)) ≤ 1 := by
      rwa [heq] at ht24_1
    have hsq : (D i : ℝ) * (D i : ℝ) = (D i : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    calc (D i : ℝ) * μ.real (rare hl (D i))
        ≤ (D i : ℝ) * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ c24))) := mul_le_mul_of_nonneg_left h1 hD0.le
      _ = 2 * (((D i : ℝ) * (D i : ℝ)) * Real.exp (-(D i : ℝ) ^ c24)) := by ring
      _ ≤ 1 := by rw [hsq]; exact ht24_1'
  -- On `X ∉ Eδ` (and `order lam X`), bound `‖Z(X)‖₂` using `cost_good_param`!
  have hZ_good : ∀ X : Fin (D i) → ℝ, order lam X → X ∉ Eδ →
      Real.sqrt (∑ a : Fin (h i + 1), (whitenedAug lam (D i) (h i) X a) ^ 2) ≤
        (1 + 2 * Real.sqrt 2 * (K_cost + 4) * (C + C_cov + 1)) *
          ((h i : ℝ) + 1) ^ 5 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ := fun X hX hnr => by
    have hnr24 : X ∉ rare hl (D i) := fun hmem => hnr (hrare_sub hmem)
    have hspec := (whiteningMat_spec (by norm_num : (0 : ℝ) < 1 / 8) (D i) (h i) hpd).2
    have hinv : ((1 / 8 : ℝ))⁻¹ = 8 := by norm_num
    have hU_each : ∀ m : Fin (h i), |centeredClippedMode lam (D i) m.val X| ≤
        (K_cost + 4) * (C + C_cov + 1) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ := fun m => by
      have hm1 : (1 : ℝ) ≤ (m.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m.val]
      have hm_le : (m.val : ℝ) + 1 ≤ (h i : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ m.isLt.le
      have hR_le : wallChebBase lam ^ m.val ≤ wallChebBase lam ^ (h i) :=
        pow_le_pow_right₀ (wallChebBase_gt_one hl).le m.isLt.le
      have htg : |traceGap hl X m.val| ≤ K_cost * C * ((h i : ℝ) + 1) ^ 3 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ := by
        have htr := transport hl hDpos (band_inside hl).le hX (trace_smooth m.val lam).continuous
          (clip_price_pos hl m.val).le (clip_lip m.val)
        have hcg := cost_good_param hl hδ0.le hDpos hnr
        rw [traceGap, abs_mul, abs_of_pos hD0]
        have hDδ : (D i : ℝ) * (D i : ℝ) ^ (-1 + δ) = (D i : ℝ) ^ δ := by
          conv_lhs => arg 1; rw [← Real.rpow_one (D i : ℝ)]
          rw [← Real.rpow_add hD0]; congr 1; ring
        have hcp : bohrWardModeClipPrice lam m.val ≤ C * ((h i : ℝ) + 1) ^ 3 * wallChebBase lam ^ (h i) := by
          have h1 := (hpkg m.val).1
          have h23 : ((m.val : ℝ) + 1) ^ 2 ≤ ((h i : ℝ) + 1) ^ 3 := by
            calc ((m.val : ℝ) + 1) ^ 2 ≤ ((h i : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hm_le 2
              _ ≤ ((h i : ℝ) + 1) ^ 3 := by nlinarith
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h23 hC.le) hR_le (by positivity) (by positivity))
        calc (D i : ℝ) * |delta hl X (bohrWardTraceMode lam m.val)|
            ≤ (D i : ℝ) * (bohrWardModeClipPrice lam m.val * (K_cost * (D i : ℝ) ^ (-1 + δ))) :=
              mul_le_mul_of_nonneg_left (htr.trans (mul_le_mul_of_nonneg_left hcg (clip_price_pos hl m.val).le)) hD0.le
          _ = K_cost * bohrWardModeClipPrice lam m.val * ((D i : ℝ) * (D i : ℝ) ^ (-1 + δ)) := by ring
          _ ≤ K_cost * (C * ((h i : ℝ) + 1) ^ 3 * wallChebBase lam ^ (h i)) * (D i : ℝ) ^ δ := by
              rw [hDδ]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcp hKcost.le) (by positivity)
          _ = K_cost * C * ((h i : ℝ) + 1) ^ 3 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ := by ring
      have hmt : |∫ Y, traceGap hl Y m.val ∂μ| ≤ 2 * C_cov * ((h i : ℝ) + 1) ^ 3 * wallChebBase lam ^ (h i) := by
        have h1 := hmean_sharp m.val
        have hD14 : (D i : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hDR1 (by norm_num)
        have h3 : ((m.val : ℝ) + 1) ^ 3 ≤ ((h i : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) hm_le 3
        calc |∫ Y, traceGap hl Y m.val ∂μ|
            ≤ C_cov * ((m.val : ℝ) + 1) ^ 3 * wallChebBase lam ^ m.val * (1 + 1) :=
              h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          _ ≤ 2 * C_cov * ((h i : ℝ) + 1) ^ 3 * wallChebBase lam ^ (h i) := by
              have := mul_le_mul (mul_le_mul_of_nonneg_left h3 hCcov.le) hR_le (by positivity) (by positivity)
              linarith
      have hzero_m : (∫ Y, modes lam Y m.val ∂μ) = 0 := by
        simp_rw [gap_center hl m.val hD2]
        rw [integral_sub (wall_int hl hD2 (gap_cont hl m.val (D i))) (integrable_const _),
          integral_const, probReal_univ, one_smul]
        exact _root_.sub_self _
      have hclip_m_bd : |∫ Y, clipped lam m.val Y ∂μ| ≤
          (3 * C + 2 * C_cov) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) := by
        have heq_c : (∫ Y, clipped lam m.val Y ∂μ) = ∫ Y, (clipped lam m.val Y - modes lam Y m.val) ∂μ := by
          rw [integral_sub (wall_int hl hD2 (clip_cont m.val lam (D i))) (wall_int hl hD2 (modes_cont hl hD2 m.val)),
            hzero_m, sub_zero]
        rw [heq_c]
        have hB_pt : ∀ (Y : Fin (D i) → ℝ), order lam Y → |clipped lam m.val Y - modes lam Y m.val| ≤
            (3 * C + 2 * C_cov) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) := fun Y hY => by
          have hth : |clipped lam m.val Y| ≤ C * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) := by
            refine (clip_bound hl m.val).trans ?_
            unfold threshold
            have hD18 : (D i : ℝ) ^ (1 / 8 : ℝ) ≤ (D i : ℝ) := by
              conv_rhs => rw [← Real.rpow_one (D i : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le hDR1 (by norm_num)
            have h4 : ((m.val : ℝ) + 1) ^ 2 * ((m.val : ℝ) + 1) ^ 2 ≤ ((h i : ℝ) + 1) ^ 4 := by
              calc ((m.val : ℝ) + 1) ^ 2 * ((m.val : ℝ) + 1) ^ 2 = ((m.val : ℝ) + 1) ^ 4 := by ring
                _ ≤ ((h i : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hm_le 4
            calc (D i : ℝ) ^ (1 / 8 : ℝ) * ((m.val : ℝ) + 1) ^ 2 * bohrWardModeClipPrice lam m.val
                ≤ (D i : ℝ) * ((m.val : ℝ) + 1) ^ 2 * (C * ((m.val : ℝ) + 1) ^ 2 * wallChebBase lam ^ m.val) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hD18 (by positivity)) (hpkg m.val).1 (clip_price_pos hl m.val).le (by positivity)
              _ = C * (((m.val : ℝ) + 1) ^ 2 * ((m.val : ℝ) + 1) ^ 2) * wallChebBase lam ^ m.val * (D i : ℝ) := by ring
              _ ≤ C * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h4 hC.le) hR_le (by positivity) (by positivity)) hD0.le
          have htgY : |traceGap hl Y m.val| ≤ 2 * C * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) := by
            have hfb : ∀ x, |x| ≤ wall lam → |bohrWardTraceMode lam m.val x| ≤ C * wallChebBase lam ^ m.val :=
              (hpkg m.val).2.1
            have hsamp : |sample Y (bohrWardTraceMode lam m.val)| ≤ C * wallChebBase lam ^ m.val := by
              unfold sample; rw [abs_mul, abs_inv, abs_of_pos hD0]
              have hs : |∑ j : Fin (D i), bohrWardTraceMode lam m.val (Y j)| ≤ (D i : ℝ) * (C * wallChebBase lam ^ m.val) :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  ((Finset.sum_le_sum fun j _ => hfb (Y j) (hY j)).trans_eq (by simp))
              calc (D i : ℝ)⁻¹ * |∑ j, bohrWardTraceMode lam m.val (Y j)|
                  ≤ (D i : ℝ)⁻¹ * ((D i : ℝ) * (C * wallChebBase lam ^ m.val)) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hD0.le)
                _ = C * wallChebBase lam ^ m.val := by field_simp [hD0.ne']
            have hint : |∫ x, bohrWardTraceMode lam m.val x ∂(qLaw hl : Measure ℝ)| ≤ C * wallChebBase lam ^ m.val := by
              rw [← Real.norm_eq_abs]
              refine (norm_integral_le_of_norm_le_const (C := C * wallChebBase lam ^ m.val)
                ((q_band hl).mono fun x hx => by
                  rw [Real.norm_eq_abs]; exact hfb x ((abs_le.mpr hx).trans (band_inside hl).le))).trans_eq
                (by rw [probReal_univ, mul_one])
            rw [traceGap, abs_mul, abs_of_pos hD0, delta]
            have hsub := (abs_sub _ _).trans (add_le_add hsamp hint)
            have hh4 : (1 : ℝ) ≤ ((h i : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (h i)])
            calc (D i : ℝ) * |sample Y (bohrWardTraceMode lam m.val) - ∫ x, bohrWardTraceMode lam m.val x ∂(qLaw hl : Measure ℝ)|
                ≤ (D i : ℝ) * (C * wallChebBase lam ^ m.val + C * wallChebBase lam ^ m.val) :=
                  mul_le_mul_of_nonneg_left hsub hD0.le
              _ = 2 * C * 1 * wallChebBase lam ^ m.val * (D i : ℝ) := by ring
              _ ≤ 2 * C * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hh4 (by positivity)) hR_le (by positivity) (by positivity)) hD0.le
          have hmt' : |∫ Z, traceGap hl Z m.val ∂μ| ≤ 2 * C_cov * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) := by
            have h34 : ((h i : ℝ) + 1) ^ 3 ≤ ((h i : ℝ) + 1) ^ 4 := by
              rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (h i)])
            have h1 : ((h i : ℝ) + 1) ^ 3 ≤ ((h i : ℝ) + 1) ^ 4 * (D i : ℝ) :=
              h34.trans (le_mul_of_one_le_right (by positivity) hDR1)
            refine hmt.trans ?_
            have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C_cov * wallChebBase lam ^ (h i) by positivity)
            linarith
          rw [gap_center hl m.val hD2 Y]
          calc |clipped lam m.val Y - (traceGap hl Y m.val - ∫ Z, traceGap hl Z m.val ∂μ)|
              ≤ |clipped lam m.val Y| + |traceGap hl Y m.val - ∫ Z, traceGap hl Z m.val ∂μ| := abs_sub _ _
            _ ≤ |clipped lam m.val Y| + (|traceGap hl Y m.val| + |∫ Z, traceGap hl Z m.val ∂μ|) :=
                add_le_add le_rfl (abs_sub _ _)
            _ ≤ (3 * C + 2 * C_cov) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) := by linarith
        let B0 := (3 * C + 2 * C_cov) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ)
        have hmaj : Integrable ((rare hl (D i)).indicator (fun _ => B0)) μ :=
          (integrable_const B0).indicator (measurable_rare (D := D i) hl)
        have hae : ∀ᵐ Y ∂μ, ‖clipped lam m.val Y - modes lam Y m.val‖ ≤ (rare hl (D i)).indicator (fun _ => B0) Y :=
          (inside lam (D i)).mono fun Y hY => by
            rw [Real.norm_eq_abs]
            by_cases hE : Y ∈ rare hl (D i)
            · rw [Set.indicator_of_mem hE]; exact hB_pt Y hY
            · rw [Set.indicator_of_notMem hE, hnoop Y hY hE m.val, _root_.sub_self, abs_zero]
        have h1 := norm_integral_le_of_norm_le hmaj hae
        rw [Real.norm_eq_abs, integral_indicator_const _ (measurable_rare (D := D i) hl), smul_eq_mul] at h1
        refine h1.trans ?_
        dsimp only [B0]
        calc μ.real (rare hl (D i)) * ((3 * C + 2 * C_cov) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ))
            = (3 * C + 2 * C_cov) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * ((D i : ℝ) * μ.real (rare hl (D i))) := by ring
          _ ≤ (3 * C + 2 * C_cov) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * 1 :=
              mul_le_mul_of_nonneg_left hPr24_D (by positivity)
          _ = _ := mul_one _
      -- Combine `|centeredClippedMode|` on `X ∉ Eδ`!
      unfold centeredClippedMode
      rw [hnoop X hX hnr24 m.val, gap_center hl m.val hD2 X]
      have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add htg hmt)) hclip_m_bd)
      have hDδ1 : 1 ≤ (D i : ℝ) ^ δ := Real.one_le_rpow hDR1 hδ0.le
      have h34 : ((h i : ℝ) + 1) ^ 3 ≤ ((h i : ℝ) + 1) ^ 4 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (h i)])
      have hfac_nn : 0 ≤ wallChebBase lam ^ (h i) := by positivity
      have h1 : K_cost * C * ((h i : ℝ) + 1) ^ 3 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ ≤
          K_cost * C * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ := by
        have hmul := mul_le_mul_of_nonneg_left h34 (show 0 ≤ K_cost * C * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ by positivity)
        linarith
      have h2 : 2 * C_cov * ((h i : ℝ) + 1) ^ 3 * wallChebBase lam ^ (h i) ≤
          2 * C_cov * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ := by
        have hA : 2 * C_cov * ((h i : ℝ) + 1) ^ 3 * wallChebBase lam ^ (h i) ≤
            2 * C_cov * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) := by
          have hmul := mul_le_mul_of_nonneg_left h34 (show 0 ≤ 2 * C_cov * wallChebBase lam ^ (h i) by positivity)
          linarith
        exact hA.trans (le_mul_of_one_le_right (by positivity) hDδ1)
      have h3 : (3 * C + 2 * C_cov) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) ≤
          (3 * C + 2 * C_cov) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ :=
        le_mul_of_one_le_right (by positivity) hDδ1
      have hcc : K_cost * C + 2 * C_cov + (3 * C + 2 * C_cov) ≤ (K_cost + 4) * (C + C_cov + 1) := by
        have hsub : (K_cost + 4) * (C + C_cov + 1) - (K_cost * C + 2 * C_cov + (3 * C + 2 * C_cov)) =
            K_cost * C_cov + K_cost + C + 4 := by ring
        have : 0 ≤ K_cost * C_cov + K_cost + C + 4 := by positivity
        linarith
      have hpos_all : 0 ≤ ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ := by positivity
      have hfinal := mul_le_mul_of_nonneg_right hcc hpos_all
      linarith [htri, h1, h2, h3, hfinal]
    -- Now assemble `‖Z(X)‖₂` on `X ∉ Eδ`!
    let Umax : ℝ := (K_cost + 4) * (C + C_cov + 1) * ((h i : ℝ) + 1) ^ 4 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ
    have hUmax_nn : 0 ≤ Umax := by dsimp only [Umax]; positivity
    have hY_sq : (∑ k : Fin (h i), (whitenedMode lam (D i) (h i) X k) ^ 2) ≤
        (2 * Real.sqrt 2 * (K_cost + 4) * (C + C_cov + 1) * ((h i : ℝ) + 1) ^ 5 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ) ^ 2 := by
      have h1 := hspec (fun m => centeredClippedMode lam (D i) m.val X)
      rw [hinv] at h1
      have hsum_U : (∑ m : Fin (h i), (centeredClippedMode lam (D i) m.val X) ^ 2) ≤
          ((h i : ℝ) + 1) ^ 2 * Umax ^ 2 := by
        calc ∑ m : Fin (h i), (centeredClippedMode lam (D i) m.val X) ^ 2
            ≤ ∑ _m : Fin (h i), Umax ^ 2 := Finset.sum_le_sum fun m _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hU_each m) 2
          _ = (h i : ℝ) * Umax ^ 2 := by simp
          _ ≤ ((h i : ℝ) + 1) ^ 2 * Umax ^ 2 := by
              have : (h i : ℝ) ≤ ((h i : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (h i)]
              exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      refine h1.trans ((mul_le_mul_of_nonneg_left hsum_U (by norm_num)).trans_eq ?_)
      dsimp only [Umax]
      have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linear_combination -(((K_cost + 4) * (C + C_cov + 1) * ((h i : ℝ) + 1) ^ 5 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ) ^ 2) * h8
    have hY_rt : Real.sqrt (∑ k : Fin (h i), (whitenedMode lam (D i) (h i) X k) ^ 2) ≤
        2 * Real.sqrt 2 * (K_cost + 4) * (C + C_cov + 1) * ((h i : ℝ) + 1) ^ 5 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ := by
      exact (Real.sqrt_le_sqrt hY_sq).trans_eq (Real.sqrt_sq (by positivity))
    rw [Fin.sum_univ_succ]
    simp only [whitenedAug, Fin.cons_zero, Fin.cons_succ, one_pow]
    have hrt_add : Real.sqrt (1 + ∑ k : Fin (h i), (whitenedMode lam (D i) (h i) X k) ^ 2) ≤
        1 + Real.sqrt (∑ k : Fin (h i), (whitenedMode lam (D i) (h i) X k) ^ 2) := by
      have hsq : 1 + ∑ k : Fin (h i), (whitenedMode lam (D i) (h i) X k) ^ 2 ≤
          (1 + Real.sqrt (∑ k : Fin (h i), (whitenedMode lam (D i) (h i) X k) ^ 2)) ^ 2 := by
        rw [add_sq, one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        linarith [Real.sqrt_nonneg (∑ k : Fin (h i), (whitenedMode lam (D i) (h i) X k) ^ 2)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have h1_le : (1 : ℝ) ≤ ((h i : ℝ) + 1) ^ 5 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ := by
      have h1a : (1 : ℝ) ≤ ((h i : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (h i)])
      have h1b : (1 : ℝ) ≤ wallChebBase lam ^ (h i) := one_le_pow₀ (wallChebBase_gt_one hl).le
      have h1c : (1 : ℝ) ≤ (D i : ℝ) ^ δ := Real.one_le_rpow hDR1 hδ0.le
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ ((h i : ℝ) + 1) ^ 5 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ :=
            mul_le_mul (mul_le_mul h1a h1b zero_le_one (by positivity)) h1c zero_le_one (by positivity)
    linarith [hrt_add, hY_rt, h1_le]
  -- Now split `∫ ‖Z(X)‖₂^p ∂μ` over `Eδᶜ` and `Eδ`!
  let Agood : ℝ := K_good * ((h i : ℝ) + 1) ^ (5 * p) * (wallChebBase lam ^ p) ^ (h i) * (D i : ℝ) ^ ((p : ℝ) * δ)
  let Bbad : ℝ := (D i : ℝ) ^ ((p : ℝ) / 4)
  let fZ (X : Fin (D i) → ℝ) : ℝ :=
    (Real.sqrt (∑ a : Fin (h i + 1), (whitenedAug lam (D i) (h i) X a) ^ 2)) ^ p
  have hfZ_cont : Continuous fZ :=
    ((continuous_finset_sum _ fun a _ => (whitenedAug_cont lam (D i) (h i) a).pow 2).sqrt).pow p
  have hmaj_int : Integrable (fun X => Agood + Eδ.indicator (fun _ => Bbad) X) μ :=
    (integrable_const Agood).add ((integrable_const Bbad).indicator hEδm)
  have hae_bd : ∀ᵐ X ∂μ, ‖fZ X‖ ≤ Agood + Eδ.indicator (fun _ => Bbad) X :=
    (inside lam (D i)).mono fun X hX => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
      by_cases hE : X ∈ Eδ
      · rw [Set.indicator_of_mem hE]
        have h1 : fZ X ≤ Bbad := by
          dsimp only [fZ, Bbad]
          calc (Real.sqrt (∑ a : Fin (h i + 1), (whitenedAug lam (D i) (h i) X a) ^ 2)) ^ p
              ≤ ((D i : ℝ) ^ ((1 / 8 : ℝ) + 1 / 8)) ^ p := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsup X) p
            _ = (D i : ℝ) ^ ((p : ℝ) / 4) := by
                rw [← Real.rpow_mul_natCast hD0.le]; congr 1; ring
        have hA_nn : 0 ≤ Agood := by dsimp only [Agood, K_good]; positivity
        linarith
      · rw [Set.indicator_of_notMem hE, add_zero]
        dsimp only [fZ, Agood, K_good]
        calc (Real.sqrt (∑ a : Fin (h i + 1), (whitenedAug lam (D i) (h i) X a) ^ 2)) ^ p
            ≤ ((1 + 2 * Real.sqrt 2 * (K_cost + 4) * (C + C_cov + 1)) *
                ((h i : ℝ) + 1) ^ 5 * wallChebBase lam ^ (h i) * (D i : ℝ) ^ δ) ^ p :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (hZ_good X hX hE) p
          _ = (1 + 2 * Real.sqrt 2 * (K_cost + 4) * (C + C_cov + 1)) ^ p *
                ((h i : ℝ) + 1) ^ (5 * p) * (wallChebBase lam ^ p) ^ (h i) * (D i : ℝ) ^ ((p : ℝ) * δ) := by
              have hpow_hp : wallChebBase lam ^ (h i * p) = (wallChebBase lam ^ p) ^ (h i) := by
                rw [mul_comm, pow_mul]
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.rpow_mul_natCast hD0.le,
                mul_comm δ (p : ℝ), hpow_hp]
  have hint_bd : (∫ X, fZ X ∂μ) ≤ Agood + Bbad * μ.real Eδ := by
    have h1 := norm_integral_le_of_norm_le hmaj_int hae_bd
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => pow_nonneg (Real.sqrt_nonneg _) _),
      integral_add (integrable_const Agood) ((integrable_const Bbad).indicator hEδm),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hEδm, smul_eq_mul, mul_comm] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hint_bd (Real.rpow_nonneg hD0.le (-ε))
  refine hmul.trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · dsimp only [Agood]
    have hexp : (D i : ℝ) ^ (-ε) * (D i : ℝ) ^ ((p : ℝ) * δ) ≤ (D i : ℝ) ^ (-(ε / 2)) := by
      rw [← Real.rpow_add hD0]
      exact Real.rpow_le_rpow_of_exponent_le hDR1 (by linarith)
    calc (D i : ℝ) ^ (-ε) * (K_good * ((h i : ℝ) + 1) ^ (5 * p) * (wallChebBase lam ^ p) ^ (h i) * (D i : ℝ) ^ ((p : ℝ) * δ))
        = K_good * (((h i : ℝ) + 1) ^ (5 * p) * (wallChebBase lam ^ p) ^ (h i)) * ((D i : ℝ) ^ (-ε) * (D i : ℝ) ^ ((p : ℝ) * δ)) := by ring
      _ ≤ K_good * (((h i : ℝ) + 1) ^ (5 * p) * (wallChebBase lam ^ p) ^ (h i)) * (D i : ℝ) ^ (-(ε / 2)) :=
          mul_le_mul_of_nonneg_left hexp (by dsimp only [K_good]; positivity)
      _ = K_good * (((h i : ℝ) + 1) ^ (5 * p) * (wallChebBase lam ^ p) ^ (h i) * (D i : ℝ) ^ (-(ε / 2))) := by ring
  · dsimp only [Bbad]
    have hDe : (D i : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hDR1 (by linarith)
    have hPr : μ.real Eδ ≤ 2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)) := by
      dsimp only [μ, Eδ]; rw [← heq]; exact htailδ
    have hpow : (D i : ℝ) ^ ((p : ℝ) / 4) * (D' i : ℝ) = (D' i : ℝ) ^ ((p : ℝ) / 4 + 1) := by
      rw [heq]; conv_lhs => arg 2; rw [← Real.rpow_one (D i : ℝ)]
      rw [← Real.rpow_add hD0]
    calc (D i : ℝ) ^ (-ε) * ((D i : ℝ) ^ ((p : ℝ) / 4) * μ.real Eδ)
        ≤ 1 * ((D i : ℝ) ^ ((p : ℝ) / 4) * (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)))) :=
          mul_le_mul hDe (mul_le_mul_of_nonneg_left hPr (by positivity)) (by positivity) zero_le_one
      _ = 2 * (((D i : ℝ) ^ ((p : ℝ) / 4) * (D' i : ℝ)) * Real.exp (-(D' i : ℝ) ^ cRig)) := by ring
      _ = 2 * ((D' i : ℝ) ^ ((p : ℝ) / 4 + 1) * Real.exp (-(D' i : ℝ) ^ cRig)) := by rw [hpow]

/-- **Growing-Head Operator Decorrelation (`E[Z_a Z_b • G_D(X)] = δ_{ab} A_D + o(1)`):**
M4B.3 §6 / Kill Criterion #9. For ANY normed Banach space `E` (e.g. `ContinuousLinearMap ℝ H H`,
matrices, or `ℝ`), ANY sequence of bounded measurable maps `G_i : (Fin (D i) → ℝ) → E`, and
deterministic references `A_i : E` satisfying raw-coordinate sensitivity `‖G_i(X) - A_i‖ ≤ η_i`
on `order lam X ∧ X ∉ rareParam hl δ (D i)` with `(h i + 1) * η_i → 0` and polynomial worst-case
envelope `‖G_i(X)‖ + ‖A_i‖ ≤ C_B * (D i)^β`, the FULL `(h i + 1) × (h i + 1)` block operator
error vanishes in Frobenius (hence operator) norm:
`√(∑_{a, b} ‖E[Z_a Z_b • G_i] - δ_{ab} A_i‖²) → 0`! -/
theorem whitenedAug_operator_decorrelation (bey : BeyTheorem24) {lam δ : ℝ} (hl : 0 < lam)
    (hδ0 : 0 < δ) (hδlt : δ < 1 / 2)
    {D h : ℕ → ℕ} (hDlim : Tendsto D atTop atTop)
    (hsub : Tendsto (fun i => (h i : ℝ) / Real.log (D i : ℝ)) atTop (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : ∀ i, (Fin (D i) → ℝ) → E) (A : ∀ i, E) (η : ℕ → ℝ) (C_B β : ℝ)
    (hCB : 0 ≤ C_B) (hβ : 0 ≤ β)
    (hmeas : ∀ i, AEStronglyMeasurable (G i) (law lam (D i)))
    (hbound : ∀ i (X : Fin (D i) → ℝ), order lam X → ‖G i X‖ + ‖A i‖ ≤ C_B * (D i : ℝ) ^ β)
    (hsens : ∀ i (X : Fin (D i) → ℝ), order lam X → X ∉ rareParam hl δ (D i) → ‖G i X - A i‖ ≤ η i)
    (hη_nn : ∀ i, 0 ≤ η i)
    (hη_lim : Tendsto (fun i => ((h i : ℝ) + 1) * η i) atTop (𝓝 0)) :
    Tendsto (fun i => Real.sqrt (∑ a : Fin (h i + 1), ∑ b : Fin (h i + 1),
      ‖(∫ X, (whitenedAug lam (D i) (h i) X a * whitenedAug lam (D i) (h i) X b) • G i X ∂law lam (D i)) -
        (if a = b then A i else 0)‖ ^ 2)) atTop (𝓝 0) := by
  have hpd_ev := clippedModeCov_posDef_eventually bey hl hDlim hsub
  have hsup_ev := whitenedAug_sup_bound bey hl hDlim hsub (by norm_num : (0 : ℝ) < 1 / 8)
  let D' (n : ℕ) : ℕ := max 2 (D n)
  have hD'eq : ∀ᶠ n in atTop, D' n = D n :=
    (hDlim.eventually_ge_atTop 2).mono fun n hn => max_eq_right hn
  have hD'lim : Tendsto D' atTop atTop := by
    rw [tendsto_atTop_atTop] at hDlim ⊢
    intro b; obtain ⟨N, hN⟩ := hDlim b
    exact ⟨N, fun n hn => (hN n hn).trans (le_max_right _ _)⟩
  obtain ⟨cRig, hcRig, hTail⟩ := ranked_tail_param bey hl hδ0 hδlt D' (fun _ => le_max_left 2 _) hD'lim
  have hbad_lim : Tendsto (fun i =>
      2 * C_B * (((h i : ℝ) + 1) * ((D' i : ℝ) ^ (β + 3 / 2) * Real.exp (-(D' i : ℝ) ^ cRig)))) atTop (𝓝 0) := by
    -- Split `((h i + 1) * D^{-1}) * (D^{β + 5/2} exp(-D^c)) → 0`!
    have hA := sublog_exp_mul_rpow_tendsto_zero hDlim hsub le_rfl zero_lt_one 1
    have hB := ward_rank_exponential_tail_tendsto hcRig (β + 5 / 2) hD'lim
    have hAB : Tendsto (fun i =>
        2 * C_B * (((((h i : ℝ) + 1) ^ 1) * (1 : ℝ) ^ (h i) * (D i : ℝ) ^ (-1 : ℝ)) *
          ((D' i : ℝ) ^ (β + 5 / 2) * Real.exp (-(D' i : ℝ) ^ cRig)))) atTop (𝓝 0) := by
      simpa [mul_zero] using (hA.mul hB).const_mul (2 * C_B)
    refine hAB.congr' ?_
    filter_upwards [hD'eq, hDlim.eventually_ge_atTop 2] with i heq hD2
    have hD0 : (0 : ℝ) < D i := by positivity
    rw [heq]
    have h1 : (D i : ℝ) ^ (-1 : ℝ) * (D i : ℝ) ^ (β + 5 / 2) = (D i : ℝ) ^ (β + 3 / 2) := by
      rw [← Real.rpow_add hD0]; congr 1; ring
    simp only [pow_one, one_pow, mul_one]
    linear_combination (2 * C_B * ((h i : ℝ) + 1) * Real.exp (-(D i : ℝ) ^ cRig)) * h1
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
    (by simpa [add_zero] using hη_lim.add hbad_lim)
  filter_upwards [hpd_ev, hsup_ev, hTail, hD'eq] with i ⟨hD2, hpd⟩ hsup htail heq
  haveI := probability hl hD2
  have hDpos : 0 < D i := by omega
  have hD0 : (0 : ℝ) < D i := by positivity
  let μ := law lam (D i)
  let Eδ := rareParam hl δ (D i)
  have hEδm : MeasurableSet Eδ := measurable_rareParam hl δ (D i)
  let Z := whitenedAug lam (D i) (h i)
  have hPr : μ.real Eδ ≤ 2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)) := by
    dsimp only [μ, Eδ]; rw [← heq]; exact htail
  -- Bound each block entry `(a, b)` using exact orthonormality + Cauchy–Schwarz `E[|Z_a Z_b|] ≤ 1`!
  have hentry : ∀ a b : Fin (h i + 1),
      ‖(∫ X, (Z X a * Z X b) • G i X ∂μ) - (if a = b then A i else 0)‖ ≤
        η i + C_B * (D i : ℝ) ^ (β + 1 / 2) * μ.real Eδ := fun a b => by
    have hZ_cont : Continuous (fun X => Z X a * Z X b) :=
      (whitenedAug_cont lam (D i) (h i) a).mul (whitenedAug_cont lam (D i) (h i) b)
    have hZ_bd : ∀ X : Fin (D i) → ℝ, |Z X a * Z X b| ≤ (D i : ℝ) ^ (1 / 2 : ℝ) := fun X => by
      have ha_le : |Z X a| ≤ (D i : ℝ) ^ (1 / 4 : ℝ) := by
        have hsq : (Z X a) ^ 2 ≤ ∑ c : Fin (h i + 1), (Z X c) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        exact (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans (by
          simpa only [show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] using hsup X))
      have hb_le : |Z X b| ≤ (D i : ℝ) ^ (1 / 4 : ℝ) := by
        have hsq : (Z X b) ^ 2 ≤ ∑ c : Fin (h i + 1), (Z X c) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        exact (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans (by
          simpa only [show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] using hsup X))
      rw [abs_mul]
      calc |Z X a| * |Z X b| ≤ (D i : ℝ) ^ (1 / 4 : ℝ) * (D i : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul ha_le hb_le (abs_nonneg _) (by positivity)
        _ = (D i : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hD0]; congr 1; norm_num
    -- Integrability of `(Z_a Z_b) • G` and `(Z_a Z_b) • A`
    have hi_G : Integrable (fun X => (Z X a * Z X b) • G i X) μ := by
      refine Integrable.of_bound (hZ_cont.aestronglyMeasurable.smul (hmeas i))
        ((D i : ℝ) ^ (1 / 2 : ℝ) * (C_B * (D i : ℝ) ^ β)) ((inside lam (D i)).mono fun X hX => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hZ_bd X) (by linarith [hbound i X hX, norm_nonneg (A i)]) (norm_nonneg _) (by positivity)
    have hi_A : Integrable (fun X => (Z X a * Z X b) • A i) μ := by
      refine Integrable.of_bound (hZ_cont.aestronglyMeasurable.smul aestronglyMeasurable_const)
        ((D i : ℝ) ^ (1 / 2 : ℝ) * ‖A i‖) (ae_of_all _ fun X => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hZ_bd X) (norm_nonneg _)
    -- Exact orthonormality: `∫ (Z_a Z_b) • A = (if a = b then A else 0)`!
    have hA_int : (∫ X, (Z X a * Z X b) • A i ∂μ) = if a = b then A i else 0 := by
      rw [integral_smul_const, whitenedAug_orthonormal hl (by norm_num : (0 : ℝ) < 1 / 8) hD2 (h i) hpd a b]
      split_ifs <;> simp
    rw [← hA_int, ← integral_sub hi_G hi_A]
    have hpt_sub : ∀ X, (Z X a * Z X b) • G i X - (Z X a * Z X b) • A i = (Z X a * Z X b) • (G i X - A i) :=
      fun X => (smul_sub _ _ _).symm
    simp_rw [hpt_sub]
    let maj (X : Fin (D i) → ℝ) : ℝ :=
      η i * |Z X a * Z X b| + Eδ.indicator (fun _ => C_B * (D i : ℝ) ^ (β + 1 / 2)) X
    have hi_Zabs : Integrable (fun X => |Z X a * Z X b|) μ := wall_int hl hD2 hZ_cont.abs
    have hmaj_int : Integrable maj μ :=
      (hi_Zabs.const_mul (η i)).add ((integrable_const _).indicator hEδm)
    have hae : ∀ᵐ X ∂μ, ‖(Z X a * Z X b) • (G i X - A i)‖ ≤ maj X :=
      (inside lam (D i)).mono fun X hX => by
        rw [norm_smul, Real.norm_eq_abs]; dsimp only [maj]
        by_cases hE : X ∈ Eδ
        · rw [Set.indicator_of_mem hE]
          have hGA : ‖G i X - A i‖ ≤ C_B * (D i : ℝ) ^ β := (norm_sub_le _ _).trans (hbound i X hX)
          have h1 : |Z X a * Z X b| * ‖G i X - A i‖ ≤ C_B * (D i : ℝ) ^ (β + 1 / 2) := by
            calc |Z X a * Z X b| * ‖G i X - A i‖
                ≤ (D i : ℝ) ^ (1 / 2 : ℝ) * (C_B * (D i : ℝ) ^ β) :=
                  mul_le_mul (hZ_bd X) hGA (norm_nonneg _) (by positivity)
              _ = C_B * ((D i : ℝ) ^ β * (D i : ℝ) ^ (1 / 2 : ℝ)) := by ring
              _ = C_B * (D i : ℝ) ^ (β + 1 / 2) := by rw [← Real.rpow_add hD0]
          have hnn : 0 ≤ η i * |Z X a * Z X b| := mul_nonneg (hη_nn i) (abs_nonneg _)
          linarith
        · rw [Set.indicator_of_notMem hE, add_zero]
          calc |Z X a * Z X b| * ‖G i X - A i‖
              ≤ |Z X a * Z X b| * η i := mul_le_mul_of_nonneg_left (hsens i X hX hE) (abs_nonneg _)
            _ = η i * |Z X a * Z X b| := mul_comm _ _
    have h1 := norm_integral_le_of_norm_le hmaj_int hae
    refine h1.trans ?_
    dsimp only [maj]
    rw [integral_add (hi_Zabs.const_mul (η i)) ((integrable_const _).indicator hEδm),
      integral_const_mul, integral_indicator_const _ hEδm, smul_eq_mul, mul_comm (μ.real Eδ)]
    -- Prove `E[|Z_a Z_b|] ≤ 1` via elementary AM-GM `|Z_a Z_b| ≤ (Z_a² + Z_b²) / 2` + `E[Z_a²] = E[Z_b²] = 1`!
    have hE_Zabs : (∫ X, |Z X a * Z X b| ∂μ) ≤ 1 := by
      have hi_a2 : Integrable (fun X => (Z X a) ^ 2) μ := wall_int hl hD2 ((whitenedAug_cont lam (D i) (h i) a).pow 2)
      have hi_b2 : Integrable (fun X => (Z X b) ^ 2) μ := wall_int hl hD2 ((whitenedAug_cont lam (D i) (h i) b).pow 2)
      have hle : (∫ X, |Z X a * Z X b| ∂μ) ≤ ∫ X, ((Z X a) ^ 2 + (Z X b) ^ 2) / 2 ∂μ := by
        refine integral_mono hi_Zabs ((hi_a2.add hi_b2).div_const 2) fun X => ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|Z X a| - |Z X b|), sq_abs (Z X a), sq_abs (Z X b)]
      refine hle.trans_eq ?_
      rw [integral_div, integral_add hi_a2 hi_b2]
      have ha1 : (∫ X, (Z X a) ^ 2 ∂μ) = 1 := by
        simpa [sq] using whitenedAug_orthonormal hl (by norm_num : (0 : ℝ) < 1 / 8) hD2 (h i) hpd a a
      have hb1 : (∫ X, (Z X b) ^ 2 ∂μ) = 1 := by
        simpa [sq] using whitenedAug_orthonormal hl (by norm_num : (0 : ℝ) < 1 / 8) hD2 (h i) hpd b b
      rw [ha1, hb1]; norm_num
    nlinarith [hη_nn i]
  -- Sum over `(a, b) ∈ Fin (h i + 1) × Fin (h i + 1)`!
  let M_e := η i + C_B * (D i : ℝ) ^ (β + 1 / 2) * μ.real Eδ
  have hη0 := hη_nn i
  have hMe_nn : 0 ≤ M_e := by dsimp only [M_e]; positivity
  have hsum_le : (∑ a : Fin (h i + 1), ∑ b : Fin (h i + 1),
      ‖(∫ X, (Z X a * Z X b) • G i X ∂μ) - (if a = b then A i else 0)‖ ^ 2) ≤
      (((h i : ℝ) + 1) * M_e) ^ 2 := by
    calc ∑ a : Fin (h i + 1), ∑ b : Fin (h i + 1),
          ‖(∫ X, (Z X a * Z X b) • G i X ∂μ) - (if a = b then A i else 0)‖ ^ 2
        ≤ ∑ _a : Fin (h i + 1), ∑ _b : Fin (h i + 1), M_e ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hentry a b) 2
      _ = (((h i : ℝ) + 1) * M_e) ^ 2 := by simp; ring
  refine (Real.sqrt_le_sqrt hsum_le).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  dsimp only [M_e]
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have hpow : (D i : ℝ) ^ (β + 1 / 2) * (D' i : ℝ) = (D' i : ℝ) ^ (β + 3 / 2) := by
    rw [heq]; conv_lhs => arg 2; rw [← Real.rpow_one (D i : ℝ)]
    rw [← Real.rpow_add hD0]; congr 1; ring
  calc ((h i : ℝ) + 1) * (C_B * (D i : ℝ) ^ (β + 1 / 2) * μ.real Eδ)
      ≤ ((h i : ℝ) + 1) * (C_B * (D i : ℝ) ^ (β + 1 / 2) * (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPr (by positivity)) (by positivity)
    _ = 2 * C_B * (((h i : ℝ) + 1) * (((D i : ℝ) ^ (β + 1 / 2) * (D' i : ℝ)) * Real.exp (-(D' i : ℝ) ^ cRig))) := by ring
    _ = 2 * C_B * (((h i : ℝ) + 1) * ((D' i : ℝ) ^ (β + 3 / 2) * Real.exp (-(D' i : ℝ) ^ cRig))) := by rw [hpow]

end ExactWhitening

end ActualCovarianceAndWhitening

end SixBirdsBH.Replica.Gravitational.WallChart
