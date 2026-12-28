import SixBirdsBH.Replica.Gravitational.BohrMehlerSchur
import SixBirdsBH.Replica.Gravitational.BohrNativeSoftReturn

/-! Dimension-uniform second moment for the literal assembled pair-transfer
and winding-repaired coupling matrix, discharging the moment hypothesis of
the deterministic ideal recovery clock. -/
noncomputable section
open Filter Matrix MeasureTheory Metric Set Polynomial Polynomial.Chebyshev
open SixBirdsBH.Recovery SixBirdsQGGR SixBirdsBH.Replica.Scrambling
open scoped BigOperators ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

/-- Exact-centered raw Chebyshev trace mode `m + 1`. -/
def bohrNativeAnnularModes {W : Type*} [MeasurableSpace W] {D : ℕ}
    (μ : Measure W) (raw : W → Fin D → ℝ) (lam : ℝ) (w : W) (m : ℕ) : ℝ :=
  (∑ i, bohrWardTraceMode lam m (raw w i)) -
    ∫ t, ∑ i, bohrWardTraceMode lam m (raw t i) ∂μ

/-- Clipped literal annular latent spectrum `z_i = clip_{[-a,a]}(t_i + Δ_D(t_i; t))`. -/
def bohrNativeClippedSpectrum {W : Type*} [MeasurableSpace W] {D : ℕ}
    (μ : Measure W) (raw : W → Fin D → ℝ) (lam b₀ : ℝ) (w : W) (i : Fin D) : ℝ :=
  bohrScalarModeClip (bohrRawRadius lam)
    (hardBohrLatentSpectrum μ raw (bohrRawRadius lam)
      (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam) w i)

/-- The literal assembled pair-transfer and winding-repaired coupling matrix `B_p`.
The Gaussian pair-transfer expansion uses the old wall radius `aL = a * L`,
matching the written Chebyshev basis `T_i(x/(aL)) T_j(y/(aL))`, while the
q-Mehler kernel and Ward modes remain at radius `a = bohrRawRadius lam`. -/
def bohrNativePairCoupling {W : Type*} [MeasurableSpace W] {D : ℕ}
    (μ : Measure W) (raw : W → Fin D → ℝ) (lam b₀ : ℝ)
    (s : Fin D → ℝ) (C_off : Matrix (Fin D) (Fin D) ℂ)
    (R : ℕ → (Fin D → ℝ) → Fin D → Fin D → ℝ)
    (η : Fin D → W → ℝ) (Y : ℕ × ℕ → W → ℝ) (w : W) : Matrix (Fin D) (Fin D) ℂ :=
  let aL := bohrRawRadius lam * bohrRawWallFactor (canonicalHeatQ lam)
  let z := bohrNativeClippedSpectrum μ raw lam b₀ w
  let base := bohrMehlerBaseMatrix lam z s C_off
  let winding := bohrWindingIncrement (bohrNativeAnnularModes μ raw lam w)
    (bohrWardModeClipPrice lam) (fun n => R n z) base
  let ratio := fun i => bohrMehlerRatio lam (z i) (z i) (s i) (s i)
  bohrPairCoupling aL z base winding (fun i => η i w) ratio (fun p => Y p w)

private theorem bohr_measurable_tsum {Ω E ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (f : ι → Ω → E) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑' i, f i x) := by
  classical
  letI : Encodable ι := Encodable.ofCountable ι
  have hS : MeasurableSet {x : Ω | Summable (fun i => f i x)} := by
    have hEq : {x : Ω | Summable (fun i => f i x)} =
        ⋂ k : ℕ, ⋃ s : Finset ι, ⋂ t : Finset ι, ⋂ (_ : Disjoint t s),
          {x : Ω | ‖∑ i ∈ t, f i x‖ < ((k : ℝ) + 1)⁻¹} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, summable_iff_vanishing_norm]
      constructor
      · intro h k
        exact h ((k : ℝ) + 1)⁻¹ (by positivity)
      · intro h ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨s, hs⟩ := h k
        exact ⟨s, fun t ht => (hs t ht).trans (by simpa only [one_div] using hk)⟩
    rw [hEq]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun s =>
      MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_Iio.preimage ((Finset.measurable_sum t fun i _ => hf i).norm)
  let seq (n : ℕ) : Finset ι :=
    (Finset.range n).biUnion fun k => (Encodable.decode (α := ι) k).toFinset
  have hseq : Tendsto seq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨(b.image Encodable.encode).sup id + 1, fun n hn i hi => ?_⟩
    simp only [seq, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset]
    refine ⟨Encodable.encode i, ?_, Encodable.encodek i⟩
    have hle : Encodable.encode i ≤ (b.image Encodable.encode).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hi)
    omega
  let g (n : ℕ) (x : Ω) : E := if Summable (fun i => f i x) then ∑ i ∈ seq n, f i x else 0
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.ite hS (Finset.measurable_sum _ fun i _ => hf i) measurable_const
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.mpr fun x => ?_)
  by_cases hx : Summable (fun i => f i x)
  · simp only [g, if_pos hx]
    exact hx.hasSum.comp hseq
  · simp only [g, if_neg hx, tsum_eq_zero_of_not_summable hx]
    exact tendsto_const_nhds

private theorem bohr_matrix_l2_opNorm_measurable {W : Type*} [MeasurableSpace W] {D : ℕ}
    (B : W → Matrix (Fin D) (Fin D) ℂ) (hB : ∀ i j, Measurable fun w => B w i j) :
    Measurable fun w => ‖B w‖ := by
  let idLin : (Fin D → Fin D → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    { toFun := fun M => M
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcont : Continuous fun M : Fin D → Fin D → ℂ => ‖idLin M‖ :=
    continuous_norm.comp idLin.continuous_of_finiteDimensional
  have hmeas : Measurable fun w : W => (fun i j => B w i j) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hB i j
  exact hcont.measurable.comp hmeas

private theorem bohr_native_clipped_spectrum_measurable {W : Type*} [MeasurableSpace W]
    {D : ℕ} {lam b₀ : ℝ} (h : 0 < lam) (μ : Measure W) (raw : W → Fin D → ℝ)
    (hraw : Measurable raw) :
    Measurable (bohrNativeClippedSpectrum μ raw lam b₀) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := div_pos (by norm_num)
    (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))))
  have hrawi (j : Fin D) : Measurable fun w => raw w j := (measurable_pi_apply j).comp hraw
  have htrace (m : ℕ) : Measurable fun w =>
      ∑ j : Fin D, (T ℝ ((m : ℤ) + 1)).eval (raw w j / a) :=
    Finset.measurable_sum _ fun j _ =>
      (Polynomial.continuous _).measurable.comp ((hrawi j).div_const a)
  have hward (m : ℕ) : Measurable (bohrWardMode lam m) := by
    unfold bohrWardMode
    exact measurable_const.mul
      (((Polynomial.continuous _).measurable.comp (measurable_id.div_const _)).mul
        ((bohr_raw_q_profile_smooth h).continuous.measurable.inv))
  refine measurable_pi_lambda _ fun i => ?_
  unfold bohrNativeClippedSpectrum bohrScalarModeClip hardBohrLatentSpectrum bohrLatentCorrection
  refine measurable_const.max (measurable_const.min ((hrawi i).add ?_))
  refine bohr_measurable_tsum (fun m w =>
      bohrAnnularModeAmplitude lam b₀ m *
        bohrScalarModeClip ((D : ℝ) ^ (1 / 8 : ℝ) * (m + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam m)
          ((∑ j : Fin D, (T ℝ ((m : ℤ) + 1)).eval (raw w j / a)) -
            ∫ t, ∑ j : Fin D, (T ℝ ((m : ℤ) + 1)).eval (raw t j / a) ∂μ) / (D : ℝ) *
        bohrWardMode lam m (raw w i)) fun m => ?_
  have hclip : Measurable fun w =>
      bohrScalarModeClip ((D : ℝ) ^ (1 / 8 : ℝ) * (m + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam m)
        ((∑ j : Fin D, (T ℝ ((m : ℤ) + 1)).eval (raw w j / a)) -
          ∫ t, ∑ j : Fin D, (T ℝ ((m : ℤ) + 1)).eval (raw t j / a) ∂μ) :=
    measurable_const.max (measurable_const.min ((htrace m).sub_const _))
  exact ((measurable_const.mul hclip).div_const _).mul ((hward m).comp (hrawi i))

private theorem bohr_native_clipped_spectrum_unit {W : Type*} [MeasurableSpace W]
    {D : ℕ} {lam b₀ : ℝ} (h : 0 < lam) (μ : Measure W) (raw : W → Fin D → ℝ)
    (w : W) (i : Fin D) :
    |bohrNativeClippedSpectrum μ raw lam b₀ w i / bohrRawRadius lam| ≤ 1 := by
  let a := bohrRawRadius lam
  have ha : 0 < a := div_pos (by norm_num)
    (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))))
  rw [abs_div, abs_of_pos ha, div_le_one ha]
  unfold bohrNativeClippedSpectrum bohrScalarModeClip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem bohr_mehler_ratio_measurable_of_clipped {W : Type*} [MeasurableSpace W]
    {lam s₁ s₂ : ℝ} (h : 0 < lam) (hs₁ : |s₁ / bohrRawRadius lam| ≤ 1)
    (hs₂ : |s₂ / bohrRawRadius lam| ≤ 1) (z₁ z₂ : W → ℝ)
    (hz₁ : Measurable z₁) (hz₂ : Measurable z₂)
    (hb₁ : ∀ w, |z₁ w / bohrRawRadius lam| ≤ 1) (hb₂ : ∀ w, |z₂ w / bohrRawRadius lam| ≤ 1) :
    Measurable fun w => bohrMehlerRatio lam (z₁ w) (z₂ w) s₁ s₂ := by
  let a := bohrRawRadius lam
  let term (k : ℕ) (w : W) : ℝ :=
    bohrMehlerLogCoeff lam k *
      ((T ℝ ((k : ℤ) + 1)).eval (z₁ w / a) * (T ℝ ((k : ℤ) + 1)).eval (z₂ w / a) -
        (T ℝ ((k : ℤ) + 1)).eval (s₁ / a) * (T ℝ ((k : ℤ) + 1)).eval (s₂ / a))
  have hterm (k : ℕ) : Measurable (term k) := by
    dsimp [term]
    exact measurable_const.mul
      ((((Polynomial.continuous _).measurable.comp (hz₁.div_const a)).mul
        ((Polynomial.continuous _).measurable.comp (hz₂.div_const a))).sub_const _)
  have hEq : (fun w => bohrMehlerRatio lam (z₁ w) (z₂ w) s₁ s₂) =
      fun w => Real.exp (∑' k : ℕ, term k w) := by
    funext w
    have hser := bohr_mehler_log_ratio_series h (hb₁ w) (hb₂ w) hs₁ hs₂
    have hpos : 0 < bohrMehlerKernel lam (z₁ w) (z₂ w) / bohrMehlerKernel lam s₁ s₂ :=
      div_pos (bohr_mehler_kernel_pos h (hb₁ w) (hb₂ w)) (bohr_mehler_kernel_pos h hs₁ hs₂)
    unfold bohrMehlerRatio
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm, ← hser.tsum_eq]
  rw [hEq]
  exact Real.continuous_exp.measurable.comp (bohr_measurable_tsum term hterm)

set_option maxHeartbeats 1500000 in
/-- Entrywise and operator-norm measurability of the literal assembled
pair-transfer and winding-repaired coupling matrix. -/
theorem bohr_native_pair_coupling_measurable {W : Type*} [MeasurableSpace W]
    {D : ℕ} {lam b₀ : ℝ} (h : 0 < lam) (μ : Measure W) (raw : W → Fin D → ℝ)
    (hraw : Measurable raw) (s : Fin D → ℝ) (hs : ∀ i, |s i / bohrRawRadius lam| ≤ 1)
    (C_off : Matrix (Fin D) (Fin D) ℂ)
    (R : ℕ → (Fin D → ℝ) → Fin D → Fin D → ℝ)
    (hR : ∀ n i j, Measurable fun v : Fin D → ℝ => R n v i j)
    (η : Fin D → W → ℝ) (hη : ∀ i, Measurable (η i))
    (Y : ℕ × ℕ → W → ℝ) (hY : ∀ p, Measurable (Y p)) :
    (∀ i j, Measurable fun w => bohrNativePairCoupling μ raw lam b₀ s C_off R η Y w i j) ∧
      Measurable fun w => ‖bohrNativePairCoupling μ raw lam b₀ s C_off R η Y w‖ := by
  letI : MeasurableSpace (Matrix (Fin D) (Fin D) ℂ) := borel (Matrix (Fin D) (Fin D) ℂ)
  letI : BorelSpace (Matrix (Fin D) (Fin D) ℂ) := ⟨rfl⟩
  let a := bohrRawRadius lam
  let aL := a * bohrRawWallFactor (canonicalHeatQ lam)
  let z := bohrNativeClippedSpectrum μ raw lam b₀
  have hz : Measurable z := bohr_native_clipped_spectrum_measurable h μ raw hraw
  have hzi (i : Fin D) : Measurable fun w => z w i := (measurable_pi_apply i).comp hz
  have hz_unit (w : W) (i : Fin D) : |z w i / a| ≤ 1 :=
    bohr_native_clipped_spectrum_unit h μ raw w i
  have hbase_entry (i j : Fin D) :
      Measurable fun w => bohrMehlerBaseMatrix lam (z w) s C_off i j := by
    change Measurable fun w =>
      Complex.ofReal (bohrMehlerRatio lam (z w i) (z w j) (s i) (s j)) * C_off i j
    exact (Complex.measurable_ofReal.comp
      (bohr_mehler_ratio_measurable_of_clipped h (hs i) (hs j)
        (fun w => z w i) (fun w => z w j) (hzi i) (hzi j)
        (fun w => hz_unit w i) (fun w => hz_unit w j))).mul_const _
  have hmode (n : ℕ) : Measurable fun w => bohrNativeAnnularModes μ raw lam w n := by
    unfold bohrNativeAnnularModes bohrWardTraceMode
    exact (Finset.measurable_sum _ fun i _ =>
      (Polynomial.continuous _).measurable.comp
        (((measurable_pi_apply i).comp hraw).div_const _)).sub_const _
  have hwind_entry (i j : Fin D) :
      Measurable fun w => bohrWindingIncrement (bohrNativeAnnularModes μ raw lam w)
        (bohrWardModeClipPrice lam) (fun n => R n (z w))
        (bohrMehlerBaseMatrix lam (z w) s C_off) i j := by
    let term (n : ℕ) (w : W) : Matrix (Fin D) (Fin D) ℂ :=
      Complex.ofReal (bohrScalarModeClip
        ((D : ℝ) ^ (1 / 8 : ℝ) * (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n)
        (bohrNativeAnnularModes μ raw lam w n) / (D : ℝ)) •
        bohrWindingSchur (R n (z w)) (bohrMehlerBaseMatrix lam (z w) s C_off)
    let E : Matrix (Fin D) (Fin D) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hE (M : Matrix (Fin D) (Fin D) ℂ) : E M = M i j := rfl
    have hmat_meas (n : ℕ) : Measurable (fun w => term n w) := by
      -- Work via coordinatewise measurability on the finite-dimensional space.
      let idLin : (Fin D → Fin D → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
        ⟨⟨fun M => M, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      have hcoord (u v : Fin D) : Measurable fun w => term n w u v := by
        dsimp [term]
        change Measurable fun w =>
          Complex.ofReal (bohrScalarModeClip
            ((D : ℝ) ^ (1 / 8 : ℝ) * (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n)
            (bohrNativeAnnularModes μ raw lam w n) / (D : ℝ)) *
          (Complex.ofReal (R n (z w) u v) * bohrMehlerBaseMatrix lam (z w) s C_off u v)
        have hclip : Measurable fun w =>
            bohrScalarModeClip ((D : ℝ) ^ (1 / 8 : ℝ) * (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n)
              (bohrNativeAnnularModes μ raw lam w n) / (D : ℝ) :=
          (measurable_const.max (measurable_const.min (hmode n))).div_const _
        exact (Complex.measurable_ofReal.comp hclip).mul
          ((Complex.measurable_ofReal.comp ((hR n u v).comp hz)).mul (hbase_entry u v))
      exact idLin.continuous_of_finiteDimensional.measurable.comp
        (measurable_pi_lambda _ fun u => measurable_pi_lambda _ fun v => hcoord u v)
    have htsum_meas : Measurable fun w => ∑' n : ℕ, term n w :=
      bohr_measurable_tsum term hmat_meas
    exact E.continuous.measurable.comp htsum_meas
  have hdiag_entry (i j : Fin D) :
      Measurable fun w => bohrPairDiagonal (fun k => η k w)
        (fun k => bohrMehlerRatio lam (z w k) (z w k) (s k) (s k)) i j := by
    unfold bohrPairDiagonal
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact Complex.measurable_ofReal.comp (((hη i).mul
        (bohr_mehler_ratio_measurable_of_clipped h (hs i) (hs i)
          (fun w => z w i) (fun w => z w i) (hzi i) (hzi i)
          (fun w => hz_unit w i) (fun w => hz_unit w i))).div_const _)
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact measurable_const
  have hpair_entry (i j : Fin D) :
      Measurable fun w => bohrPairSchurIncrement aL (z w)
        (bohrMehlerBaseMatrix lam (z w) s C_off) (fun p => Y p w) i j := by
    let term (p : ℕ × ℕ) (w : W) : Matrix (Fin D) (Fin D) ℂ :=
      (Y p w : ℂ) • (bohrChebyshevDiag aL (z w) p.1 *
        bohrMehlerBaseMatrix lam (z w) s C_off * bohrChebyshevDiag aL (z w) p.2)
    let E : Matrix (Fin D) (Fin D) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hmat_meas (p : ℕ × ℕ) : Measurable (fun w => term p w) := by
      let idLin : (Fin D → Fin D → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
        ⟨⟨fun M => M, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      have hcoord (u v : Fin D) : Measurable fun w => term p w u v := by
        have hEq : (fun w => term p w u v) = fun w =>
            (Y p w : ℂ) * (Complex.ofReal ((T ℝ (p.1 : ℤ)).eval (z w u / aL)) *
              bohrMehlerBaseMatrix lam (z w) s C_off u v *
              Complex.ofReal ((T ℝ (p.2 : ℤ)).eval (z w v / aL))) := by
          funext w
          simp [term, bohrChebyshevDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
        rw [hEq]
        have hTu : Measurable fun w => Complex.ofReal ((T ℝ (p.1 : ℤ)).eval (z w u / aL)) :=
          Complex.measurable_ofReal.comp
            ((Polynomial.continuous _).measurable.comp ((hzi u).div_const aL))
        have hTv : Measurable fun w => Complex.ofReal ((T ℝ (p.2 : ℤ)).eval (z w v / aL)) :=
          Complex.measurable_ofReal.comp
            ((Polynomial.continuous _).measurable.comp ((hzi v).div_const aL))
        exact (Complex.measurable_ofReal.comp (hY p)).mul ((hTu.mul (hbase_entry u v)).mul hTv)
      exact idLin.continuous_of_finiteDimensional.measurable.comp
        (measurable_pi_lambda _ fun u => measurable_pi_lambda _ fun v => hcoord u v)
    have htsum_meas : Measurable fun w =>
        Complex.ofReal ((D : ℝ)⁻¹) • ∑' p : ℕ × ℕ, term p w :=
      measurable_const.smul (bohr_measurable_tsum term hmat_meas)
    exact E.continuous.measurable.comp htsum_meas
  have hentry (i j : Fin D) :
      Measurable fun w => bohrNativePairCoupling μ raw lam b₀ s C_off R η Y w i j := by
    change Measurable fun w =>
      bohrMehlerBaseMatrix lam (z w) s C_off i j +
      bohrWindingIncrement (bohrNativeAnnularModes μ raw lam w)
        (bohrWardModeClipPrice lam) (fun n => R n (z w))
        (bohrMehlerBaseMatrix lam (z w) s C_off) i j +
      bohrPairDiagonal (fun k => η k w)
        (fun k => bohrMehlerRatio lam (z w k) (z w k) (s k) (s k)) i j +
      bohrPairSchurIncrement aL (z w)
        (bohrMehlerBaseMatrix lam (z w) s C_off) (fun p => Y p w) i j
    exact (((hbase_entry i j).add (hwind_entry i j)).add (hdiag_entry i j)).add (hpair_entry i j)
  exact ⟨hentry, bohr_matrix_l2_opNorm_measurable _ hentry⟩

set_option maxHeartbeats 1500000 in
/-- Dimension-uniform second moment of the literal assembled pair-transfer
and winding-repaired coupling matrix. The single constant `M > 0` depends
only on fixed `lam`, the reference operator ceiling `C_*`, the winding decay
constant `p`, and the Gaussian envelopes `(Λ, V, t)`. -/
theorem bohr_native_pair_coupling_moment {lam b₀ C_star p t : ℝ}
    (h : 0 < lam) (hC : 0 ≤ C_star) (hp : 0 ≤ p) (ht : 0 < t) (ht₁ : t < 1)
    (Λ V : ℝ≥0) :
    ∃ M : ℝ, 0 < M ∧ ∀ {W : Type*} [MeasurableSpace W] (μ : Measure W) [IsProbabilityMeasure μ]
      {D : ℕ}, 0 < D →
      ∀ (raw : W → Fin D → ℝ) (s : Fin D → ℝ),
      (∀ i, |s i / bohrRawRadius lam| ≤ 1) →
      ∀ (C_off : Matrix (Fin D) (Fin D) ℂ), ‖C_off‖ ≤ C_star →
      ∀ (R : ℕ → (Fin D → ℝ) → Fin D → Fin D → ℝ) (P : ℕ → ℝ),
      (∀ n, 0 ≤ P n ∧ P n ≤ p * (n + 1 : ℝ) * Real.exp (-(3 * lam / 2) * (n + 1 : ℝ))) →
      (∀ n (z : Fin D → ℝ), (∀ i, |z i / bohrRawRadius lam| ≤ 1) →
        ∀ C : Matrix (Fin D) (Fin D) ℂ, ‖bohrWindingSchur (R n z) C‖ ≤ P n * ‖C‖) →
      ∀ (η : Fin D → W → ℝ) (Y : ℕ × ℕ → W → ℝ)
        (vη : Fin D → ℝ≥0) (vY : ℕ × ℕ → ℝ≥0),
      (∀ i, Measurable (η i)) → (∀ q, Measurable (Y q)) →
      (∀ i, μ.map (η i) = ProbabilityTheory.gaussianReal 0 (vη i)) →
      (∀ q, μ.map (Y q) = ProbabilityTheory.gaussianReal 0 (vY q)) →
      (∀ i, vη i ≤ Λ) →
      (∀ q, (vY q : ℝ) ≤ (V : ℝ) * t ^ (2 * q.1 + 2 * q.2)) →
      (∫⁻ x, ENNReal.ofReal
        (‖bohrNativePairCoupling μ raw lam b₀ s C_off R η Y x‖ ^ 2) ∂μ) ≤
        ENNReal.ofReal (M ^ 2) := by
  obtain ⟨_, _, _, CL, _, _, _, hCL, hL, _⟩ := bohr_ward_native_envelopes h
  let P_env (n : ℕ) : ℝ := p * (n + 1 : ℝ) * Real.exp (-(3 * lam / 2) * (n + 1 : ℝ))
  have hP_env_nonneg (n : ℕ) : 0 ≤ P_env n := by dsimp [P_env]; positivity
  have hsum_env : Summable (fun n : ℕ => (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n * P_env n) :=
    bohr_winding_mode_price_summable (bohrWardModeClipPrice lam) P_env
      (fun n => (hL n).1) hP_env_nonneg p CL (lam / 2) lam hCL h (by linarith)
      (fun n => (hL n).2.trans (by linarith)) (fun _ => le_rfl)
  let A_env : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n * P_env n
  have hA_env : 0 ≤ A_env :=
    tsum_nonneg fun n => mul_nonneg (mul_nonneg (sq_nonneg _) (hL n).1) (hP_env_nonneg n)
  let B_star : ℝ := Real.exp (2 * bohrMehlerLogPrice lam) * C_star
  let R_star : ℝ := Real.exp (bohrMehlerLogPrice lam)
  have hB_star : 0 ≤ B_star := mul_nonneg (Real.exp_pos _).le hC
  have hR_star : 0 ≤ R_star := (Real.exp_pos _).le
  let M : ℝ := max 1 (B_star * (1 + A_env) + R_star * Real.sqrt (Λ : ℝ) +
    B_star * (Real.sqrt (V : ℝ) / (1 - t) ^ 2))
  refine ⟨M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro W _ μ _ D hD raw s hs C_off hCoff R P hP hR η Y vη vY hη hY hmapη hmapY hΛ hV
  let a := bohrRawRadius lam
  let Lfac := bohrRawWallFactor (canonicalHeatQ lam)
  let aL := a * Lfac
  have hLfac : (1 : ℝ) ≤ Lfac := bohr_raw_wall_factor_ge_one (canonicalHeatQ lam)
  let z (x : W) := bohrNativeClippedSpectrum μ raw lam b₀ x
  let base (x : W) := bohrMehlerBaseMatrix lam (z x) s C_off
  let winding (x : W) := bohrWindingIncrement (bohrNativeAnnularModes μ raw lam x)
    (bohrWardModeClipPrice lam) (fun n => R n (z x)) (base x)
  let ratio (x : W) (i : Fin D) := bohrMehlerRatio lam (z x i) (z x i) (s i) (s i)
  have hsumP : Summable (fun n : ℕ => (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n * P n) :=
    hsum_env.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (sq_nonneg _) (hL n).1) (hP n).1)
      (fun n => mul_le_mul_of_nonneg_left (hP n).2 (mul_nonneg (sq_nonneg _) (hL n).1))
  have hsumP_le : (∑' n : ℕ, (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n * P n) ≤ A_env :=
    hsumP.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (hP n).2 (mul_nonneg (sq_nonneg _) (hL n).1))
      hsum_env
  have hscale_le : bohrLatentScale D ≤ 1 := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    rw [bohr_latent_scale_exact hD]
    exact Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
  have hsource : ∀ᵐ x ∂μ, ‖base x‖ ≤ B_star ∧ ‖winding x‖ ≤ B_star * A_env ∧
      (∀ i, |ratio x i| ≤ R_star) ∧ (∀ i, |z x i / aL| ≤ 1) := by
    refine ae_of_all _ fun x => ?_
    have hz_unit : ∀ i, |z x i / a| ≤ 1 := bohr_native_clipped_spectrum_unit h μ raw x
    have hz_aL : ∀ i, |z x i / aL| ≤ 1 := fun i => by
      have hEq : z x i / aL = (z x i / a) / Lfac := by dsimp [aL]; rw [div_mul_eq_div_div]
      rw [hEq, abs_div, abs_of_pos (zero_lt_one.trans_le hLfac)]
      exact (div_le_self (abs_nonneg _) hLfac).trans (hz_unit i)
    have hbase_le : ‖base x‖ ≤ B_star :=
      (bohr_mehler_base_schur_bound h (z x) s hz_unit hs C_off).trans
        (mul_le_mul_of_nonneg_left hCoff (Real.exp_pos _).le)
    have hwind_le : ‖winding x‖ ≤ B_star * A_env := by
      have hw := bohr_winding_matrix_norm hD (bohrNativeAnnularModes μ raw lam x)
        (bohrWardModeClipPrice lam) P (fun n => R n (z x)) (base x)
        (fun n => (hL n).1) (fun n => hR n (z x) hz_unit (base x)) hsumP
      have hscale_nonneg : 0 ≤ bohrLatentScale D := by unfold bohrLatentScale; positivity
      calc
        ‖winding x‖ ≤ bohrLatentScale D * ‖base x‖ *
            (∑' n : ℕ, (n + 1 : ℝ) ^ 2 * bohrWardModeClipPrice lam n * P n) := hw
        _ ≤ 1 * B_star * A_env :=
          mul_le_mul (mul_le_mul hscale_le hbase_le (norm_nonneg _) zero_le_one)
            hsumP_le (tsum_nonneg fun n => mul_nonneg (mul_nonneg (sq_nonneg _) (hL n).1) (hP n).1)
            (mul_nonneg zero_le_one hB_star)
        _ = B_star * A_env := by ring
    have hratio_le : ∀ i, |ratio x i| ≤ R_star := fun i =>
      bohr_mehler_diagonal_ratio_bound h (hz_unit i) (hs i)
    exact ⟨hbase_le, hwind_le, hratio_le, hz_aL⟩
  have hmom := bohr_pair_source_norm_moment μ hD aL z base winding η ratio Y
    hη hY Λ V vη vY hmapη hmapY hΛ ht ht₁ hV B_star A_env R_star hB_star hA_env hR_star hsource
  refine hmom.trans (ENNReal.ofReal_le_ofReal ?_)
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hBdiv : B_star / (D : ℝ) ≤ B_star := div_le_self hB_star hD1
  have hM_le : B_star * (1 + A_env) + R_star * Real.sqrt (Λ : ℝ) +
      (B_star / (D : ℝ)) * (Real.sqrt (V : ℝ) / (1 - t) ^ 2) ≤ M := by
    have hVnonneg : 0 ≤ Real.sqrt (V : ℝ) / (1 - t) ^ 2 := by positivity
    have hstep : (B_star / (D : ℝ)) * (Real.sqrt (V : ℝ) / (1 - t) ^ 2) ≤
        B_star * (Real.sqrt (V : ℝ) / (1 - t) ^ 2) :=
      mul_le_mul_of_nonneg_right hBdiv hVnonneg
    exact (add_le_add_right hstep _).trans (le_max_right _ _)
  have hM_nonneg : 0 ≤ B_star * (1 + A_env) + R_star * Real.sqrt (Λ : ℝ) +
      (B_star / (D : ℝ)) * (Real.sqrt (V : ℝ) / (1 - t) ^ 2) := by
    have : 0 ≤ (D : ℝ) := by positivity
    positivity
  exact pow_le_pow_left₀ hM_nonneg hM_le 2

set_option maxHeartbeats 1500000 in
/-- Deterministic ideal late-clock recovery directly on the literal annular
soft spectrum and the literal assembled pair-transfer and winding-repaired
coupling matrix, with no external second-moment assumption. -/
theorem bohr_native_pair_soft_ideal_recovery {W : Type*} [MeasurableSpace W]
    {lam b₀ C_star p t : ℝ} (h : 0 < lam) (hb₀ : 0 < b₀)
    (hC : 0 ≤ C_star) (hp : 0 ≤ p) (ht : 0 < t) (ht₁ : t < 1) (Λ V : ℝ≥0) :
    ∀ᶠ D : ℕ in atTop, ∀ (μ : Measure W) [IsProbabilityMeasure μ]
      {Φ g Ω δ τ : ℝ}, 0 < Φ → 0 < g → 0 < Ω → ∀ (hδ : 0 < δ), 0 < τ →
      ∀ (raw : W → Fin D → ℝ), Measurable raw →
      Measure.map raw μ = bohrRawSpectrumLaw D (bohrRawPotential (canonicalHeatQ lam))
        (-(bohrRawWallScale (canonicalHeatQ lam) * bohrRawWallFactor (canonicalHeatQ lam)))
        (bohrRawWallScale (canonicalHeatQ lam) * bohrRawWallFactor (canonicalHeatQ lam)) →
      ∀ (s : Fin D → ℝ), (∀ i, |s i / bohrRawRadius lam| ≤ 1) →
      ∀ (C_off : Matrix (Fin D) (Fin D) ℂ), ‖C_off‖ ≤ C_star →
      ∀ (R : ℕ → (Fin D → ℝ) → Fin D → Fin D → ℝ) (P : ℕ → ℝ),
      (∀ n i j, Measurable fun v : Fin D → ℝ => R n v i j) →
      (∀ n, 0 ≤ P n ∧ P n ≤ p * (n + 1 : ℝ) * Real.exp (-(3 * lam / 2) * (n + 1 : ℝ))) →
      (∀ n (z : Fin D → ℝ), (∀ i, |z i / bohrRawRadius lam| ≤ 1) →
        ∀ C : Matrix (Fin D) (Fin D) ℂ, ‖bohrWindingSchur (R n z) C‖ ≤ P n * ‖C‖) →
      ∀ (η : Fin D → W → ℝ) (Y : ℕ × ℕ → W → ℝ)
        (vη : Fin D → ℝ≥0) (vY : ℕ × ℕ → ℝ≥0),
      (∀ i, Measurable (η i)) → (∀ q, Measurable (Y q)) →
      (∀ i, μ.map (η i) = ProbabilityTheory.gaussianReal 0 (vη i)) →
      (∀ q, μ.map (Y q) = ProbabilityTheory.gaussianReal 0 (vY q)) →
      (∀ i, vη i ≤ Λ) →
      (∀ q, (vY q : ℝ) ≤ (V : ℝ) * t ^ (2 * q.1 + 2 * q.2)) →
      ∃ (N : ℕ) (good : Set (W × ℝ)), MeasurableSet good ∧
        ENNReal.ofReal (1 - 2 / (D : ℝ) - (D - 1 : ℝ) / (D : ℝ) ^ 2) ≤
          (μ.prod softBohrUniform) good ∧
        ∀ q ∈ good, ∀ n ≥ N,
          let E := bohrNativeSoftEnergy μ raw lam b₀ Φ q.1
          let B := bohrNativePairCoupling μ raw lam b₀ s C_off R η Y q.1
          let O := selectedBohrCoupling (canonicalHeatQ lam) (softBohrCoupling B q.2)
          ∃ decoder : KrausFamily (BohrRadiation E n) (Fin D)
              (Option (BohrRadiation E n)),
            ∀ (r : ℕ) (X : Matrix (Fin r × Fin D) (Fin r × Fin D) ℂ),
              traceNorm (krausMap (KrausFamily.withReference (Fin r)
                ((bohrRetainedRadiationChannel E O g Ω hδ.le n).comp decoder)).op X - X) ≤
                  τ * traceNorm X := by
  obtain ⟨M, hM, hMoment⟩ := bohr_native_pair_coupling_moment (b₀ := b₀) h hC hp ht ht₁ Λ V
  filter_upwards [eventually_gt_atTop (0 : ℕ), bohr_native_soft_ideal_recovery (W := W) h hb₀]
    with D hD hRec
  intro μ _ Φ g Ω δ τ hΦ hg hΩ hδ hτ raw hraw hRaw s hs C_off hCoff R P hRmeas hP hR
    η Y vη vY hη hY hmapη hmapY hΛ hV
  have hMeas := bohr_native_pair_coupling_measurable (b₀ := b₀) h μ raw hraw s hs C_off R hRmeas η hη Y hY
  have hMom := hMoment μ hD raw s hs C_off hCoff R P hP hR η Y vη vY hη hY hmapη hmapY hΛ hV
  exact hRec μ hΦ hg hΩ hδ hM hτ raw hraw hRaw
    (bohrNativePairCoupling μ raw lam b₀ s C_off R η Y) hMeas.1 hMeas.2 hMom

#print axioms bohr_native_pair_coupling_measurable
#print axioms bohr_native_pair_coupling_moment
#print axioms bohr_native_pair_soft_ideal_recovery

end SixBirdsBH.Replica.Gravitational
