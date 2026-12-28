import SixBirdsBH.Replica.Gravitational.BohrSoftNorm
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The second-moment price of the old source's rescaled diagonal
Gaussian maximum. Correlations of different coordinates are retained. -/
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SixBirdsBH.Replica.Gravitational

variable {Ω : Type*} [MeasurableSpace Ω]

theorem bohr_centered_gaussian_square (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f)
    (v : ℝ≥0) (hmap : μ.map f = gaussianReal 0 v) :
    (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ) = (v : ℝ≥0∞) := by
  have hl : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ) = ∫⁻ x : ℝ, ENNReal.ofReal (x^2) ∂(μ.map f) :=
    (lintegral_map (f := fun x : ℝ => ENNReal.ofReal (x^2)) (by fun_prop) hf).symm
  rw [hl, hmap]
  have hi : Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
    exact h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  have hv := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  rw [show (∫ x : ℝ, x^2 ∂gaussianReal 0 v) = (v : ℝ) by
      simpa only [id_eq, integral_id_gaussianReal, sub_zero] using hv,
    ENNReal.ofReal_coe_nnreal]

def bohrGaussianDiagonalPrice {D : ℕ} (f : Fin D → Ω → ℝ) (x : Ω) : ℝ :=
  ((Finset.univ.sup (fun i => ‖f i x‖₊) : ℝ≥0) : ℝ) / Real.sqrt (D : ℝ)

omit [MeasurableSpace Ω] in
private theorem bohr_diagonal_price_dominates {D : ℕ} (hD : 0 < D)
    (f : Fin D → Ω → ℝ) (x : Ω) :
    (bohrGaussianDiagonalPrice f x)^2 ≤ (∑ i, (f i x)^2) / (D : ℝ) := by
  let a (i : Fin D) : ℝ≥0 := ‖f i x‖₊
  letI : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty a
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  change (((Finset.univ.sup a : ℝ≥0) : ℝ) / Real.sqrt (D : ℝ))^2 ≤ _
  rw [div_pow, Real.sq_sqrt hD'.le, hi]
  refine (div_le_div_iff_of_pos_right hD').2 ?_
  change ‖f i x‖^2 ≤ _
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (f j x)) (Finset.mem_univ i)

/-- A covariance ceiling on every marginal is enough for the diagonal
maximum price. Its squared L² norm is bounded by the covariance ceiling,
uniformly over the admitted dimensions and without independence. -/
theorem bohr_gaussian_diagonal_max_moment (μ : Measure Ω) {D : ℕ} (hD : 0 < D)
    (f : Fin D → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (v : Fin D → ℝ≥0) (Λ : ℝ≥0) (hv : ∀ i, v i ≤ Λ)
    (hmap : ∀ i, μ.map (f i) = gaussianReal 0 (v i)) :
    (∫⁻ x, ENNReal.ofReal ((bohrGaussianDiagonalPrice f x)^2) ∂μ) ≤ (Λ : ℝ≥0∞) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hm (i : Fin D) : Measurable (fun x => ENNReal.ofReal ((f i x)^2)) :=
    ENNReal.measurable_ofReal.comp ((hf i).pow_const 2)
  calc
    _ ≤ ∫⁻ x, (∑ i, ENNReal.ofReal ((f i x)^2)) * (ENNReal.ofReal ((D : ℝ)⁻¹)) ∂μ := by
      apply lintegral_mono
      intro x
      have h := ENNReal.ofReal_le_ofReal (bohr_diagonal_price_dominates hD f x)
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
      exact h
    _ = (∑ i, (v i : ℝ≥0∞)) * ENNReal.ofReal ((D : ℝ)⁻¹) := by
      rw [lintegral_mul_const _ (Finset.measurable_sum _ fun i _ => hm i),
        lintegral_finset_sum _ (fun i _ => hm i)]
      simp_rw [bohr_centered_gaussian_square μ _ (hf _) (v _) (hmap _)]
    _ ≤ (∑ _i : Fin D, (Λ : ℝ≥0∞)) * ENNReal.ofReal ((D : ℝ)⁻¹) := by
      gcongr with i
      exact_mod_cast hv i
    _ = (Λ : ℝ≥0∞) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_inv_of_pos hD', ENNReal.ofReal_natCast, mul_comm (D : ℝ≥0∞), mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast hD.ne') (ENNReal.natCast_ne_top D), mul_one]

private theorem bohr_weighted_sum_price {ι : Type*} (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (has : Summable a) (y : ι → ℝ) (hy : Summable fun i => (y i)^2/a i) :
    (Summable fun i => |y i|) ∧ (∑' i, |y i|)^2 ≤ (∑' i, a i)*(∑' i, (y i)^2/a i) := by
  let bound := (∑' i, a i)*(∑' i, (y i)^2/a i)
  have hn : ∀ i, 0 ≤ (y i)^2/a i := fun i => div_nonneg (sq_nonneg _) (ha i).le
  have hb : 0 ≤ bound := mul_nonneg (tsum_nonneg fun i => (ha i).le) (tsum_nonneg hn)
  have hs (s : Finset ι) : (∑ i ∈ s, |y i|)^2 ≤ bound := by
    by_cases h : s.Nonempty
    · have hp : 0 < ∑ i ∈ s, a i := Finset.sum_pos (fun i _ => ha i) h
      have hcs := (div_le_iff₀ hp).mp (Finset.sq_sum_div_le_sum_sq_div s (fun i => |y i|)
        (fun i _ => ha i))
      simp only [sq_abs] at hcs
      rw [mul_comm] at hcs
      exact hcs.trans (mul_le_mul (has.sum_le_tsum s (fun i _ => (ha i).le))
        (hy.sum_le_tsum s (fun i _ => hn i)) (Finset.sum_nonneg fun i _ => hn i)
        (tsum_nonneg fun i => (ha i).le))
    · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hb
  have hs' (s : Finset ι) : ∑ i ∈ s, |y i| ≤ Real.sqrt bound := by
    nlinarith [hs s, Real.sq_sqrt hb, Real.sqrt_nonneg bound,
      Finset.sum_nonneg (fun i (_ : i ∈ s) => abs_nonneg (y i))]
  have H := summable_of_sum_le (fun i => abs_nonneg (y i)) hs'
  refine ⟨H, ?_⟩
  have hp : 0 ≤ ∑' i, |y i| := tsum_nonneg (fun i => abs_nonneg (y i))
  change (∑' i, |y i|)^2 ≤ bound
  nlinarith [H.tsum_le_of_sum_le hs', Real.sq_sqrt hb, Real.sqrt_nonneg bound]

/-- Countable weighted Cauchy–Schwarz with a second-moment envelope.
The terms may share an arbitrary common law. -/
theorem weighted_series_second_moment {ι : Type*} [Countable ι]
    (μ : Measure Ω) (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (V : ℝ≥0) (a : ι → ℝ) (ha : ∀ i, 0 < a i) (has : Summable a)
    (hbudget : ∀ i, (∫⁻ x, ENNReal.ofReal ((Y i x)^2) ∂μ) ≤ ENNReal.ofReal ((V : ℝ)*a i^2)) :
    (∀ᵐ x ∂μ, Summable fun i => |Y i x|) ∧
      (∫⁻ x, ENNReal.ofReal ((∑' i, |Y i x|)^2) ∂μ) ≤
        ENNReal.ofReal ((V : ℝ)*(∑' i, a i)^2) := by
  let f (i : ι) (x : Ω) : ℝ := (Y i x)^2/a i
  let F (x : Ω) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (f i x)
  let S := ∑' i, a i
  have hn (i : ι) (x : Ω) : 0 ≤ f i x := div_nonneg (sq_nonneg _) (ha i).le
  have hm (i : ι) : Measurable (fun x => ENNReal.ofReal (f i x)) := by
    dsimp [f]
    exact ENNReal.measurable_ofReal.comp (((hY i).pow_const 2).div_const _)
  have hF : AEMeasurable F μ := AEMeasurable.ennreal_tsum (fun i => (hm i).aemeasurable)
  have hS : 0 ≤ S := tsum_nonneg (fun i => (ha i).le)
  have hprice (i : ι) : (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ≤ ENNReal.ofReal ((V : ℝ)*a i) := by
    dsimp [f]
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
    have hmi : Measurable (fun x => ENNReal.ofReal ((Y i x)^2)) :=
      ENNReal.measurable_ofReal.comp ((hY i).pow_const 2)
    rw [lintegral_mul_const _ hmi]
    refine (mul_le_mul' (hbudget i) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [(ha i).ne']
  have hFprice : (∫⁻ x, F x ∂μ) ≤ ENNReal.ofReal ((V : ℝ)*S) := by
    dsimp [F]
    rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
    refine (ENNReal.tsum_le_tsum hprice).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg V.coe_nonneg (ha i).le)
      (has.mul_left (V : ℝ)), tsum_mul_left]
  have haesum : ∀ᵐ x ∂μ, Summable (fun i => f i x) := by
    have hfin : (∫⁻ x, F x ∂μ) ≠ ∞ := (hFprice.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [ae_lt_top' hF hfin] with x hx
    let b (i : ι) : ℝ≥0 := ⟨f i x, hn i x⟩
    have hb (i : ι) : ((b i : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (f i x) := by
      exact ENNReal.ofReal_coe_nnreal.symm
    have hx' : (∑' i, (b i : ℝ≥0∞)) ≠ ∞ := by simpa only [hb] using hx.ne
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hx'
  refine ⟨haesum.mono (fun x hx => (bohr_weighted_sum_price a ha has (fun i => Y i x) hx).1), ?_⟩
  have hdom : (∫⁻ x, ENNReal.ofReal ((∑' i, |Y i x|)^2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal S * F x ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [haesum] with x hx
    have h := (bohr_weighted_sum_price a ha has (fun i => Y i x) hx).2
    change (∑' i, |Y i x|)^2 ≤ S*(∑' i, f i x) at h
    simpa only [ENNReal.ofReal_mul hS, ENNReal.ofReal_tsum_of_nonneg (fun i => hn i x) hx]
      using ENNReal.ofReal_le_ofReal h
  refine hdom.trans ?_
  rw [lintegral_const_mul'' _ hF]
  refine (mul_le_mul' le_rfl hFprice).trans_eq ?_
  rw [← ENNReal.ofReal_mul hS]
  congr 1
  ring

/-- Sum a countable Gaussian field with summable positive amplitude
weights. The actual absolute coefficient sum is finite almost surely.
Only the marginal variances enter its L² bound. -/
theorem bohr_gaussian_coefficient_price {ι : Type*} [Countable ι]
    (μ : Measure Ω) (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (v : ι → ℝ≥0) (V : ℝ≥0) (a : ι → ℝ) (ha : ∀ i, 0 < a i) (has : Summable a)
    (hmap : ∀ i, μ.map (Y i) = gaussianReal 0 (v i))
    (hv : ∀ i, (v i : ℝ) ≤ (V : ℝ)*a i^2) :
    (∀ᵐ x ∂μ, Summable fun i => |Y i x|) ∧
      (∫⁻ x, ENNReal.ofReal ((∑' i, |Y i x|)^2) ∂μ) ≤
        ENNReal.ofReal ((V : ℝ)*(∑' i, a i)^2) := by
  refine weighted_series_second_moment μ Y hY V a ha has (fun i => ?_)
  rw [bohr_centered_gaussian_square μ _ (hY i) (v i) (hmap i), ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hv i)

private theorem bohr_geometric_pair_weight {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    Summable (fun p : ℕ × ℕ => t^(p.1+p.2)) ∧
      (∑' p : ℕ × ℕ, t^(p.1+p.2)) = (1-t)⁻¹^2 := by
  let w (p : ℕ × ℕ) : ℝ≥0 := ⟨t^(p.1+p.2), by positivity⟩
  have hg := summable_geometric_of_lt_one ht.le ht₁
  have hg' : (∑' i : ℕ, ENNReal.ofReal (t^i)) = ENNReal.ofReal ((1-t)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hg,
      tsum_geometric_of_lt_one ht.le ht₁]
  have hsum : (∑' p, (w p : ℝ≥0∞)) = ENNReal.ofReal ((1-t)⁻¹^2) := by
    simp only [← ENNReal.ofReal_coe_nnreal, w]
    change (∑' p : ℕ × ℕ, ENNReal.ofReal (t^(p.1+p.2))) = _
    rw [ENNReal.tsum_prod']
    simp_rw [pow_add, ENNReal.ofReal_mul (pow_nonneg ht.le _), ENNReal.tsum_mul_left, hg',
      ENNReal.tsum_mul_right, hg', ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr ht₁.le)), pow_two]
  have hws := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (hsum ▸ ENNReal.ofReal_ne_top)
  refine ⟨hws, ?_⟩
  have h := congrArg ENNReal.toReal hsum
  rw [← ENNReal.coe_tsum (NNReal.summable_coe.mp hws), ENNReal.coe_toReal, NNReal.coe_tsum,
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-- The source's two-index geometric envelope gives exactly the squared
L² price `V/(1-t)^4` for its untruncated sum of coefficients. -/
theorem bohr_gaussian_pair_field_price (μ : Measure Ω) (Y : ℕ × ℕ → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (v : ℕ × ℕ → ℝ≥0) (V : ℝ≥0)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hmap : ∀ i, μ.map (Y i) = gaussianReal 0 (v i))
    (hv : ∀ i, (v i : ℝ) ≤ (V : ℝ)*t^(2*i.1+2*i.2)) :
    (∀ᵐ x ∂μ, Summable fun i => |Y i x|) ∧
      (∫⁻ x, ENNReal.ofReal ((∑' i, |Y i x|)^2) ∂μ) ≤ ENNReal.ofReal ((V : ℝ)/(1-t)^4) := by
  obtain ⟨hs, he⟩ := bohr_geometric_pair_weight ht ht₁
  have hvar (i : ℕ × ℕ) : (v i : ℝ) ≤ (V : ℝ)*(t^(i.1+i.2))^2 := by
    rw [← pow_mul, show (i.1+i.2)*2 = 2*i.1+2*i.2 by omega]
    exact hv i
  obtain ⟨hfin, hprice⟩ := bohr_gaussian_coefficient_price μ Y hY v V
    (fun p => t^(p.1+p.2)) (fun _ => by positivity) hs hmap hvar
  refine ⟨hfin, hprice.trans_eq ?_⟩
  rw [he]
  congr 1
  rw [← pow_mul, inv_pow, div_eq_mul_inv]

private theorem bohr_real_eLpNorm_sq (μ : Measure Ω) (f : Ω → ℝ) :
    (eLpNorm f 2 μ)^2 = ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul_natCast, show (1/(2 : ℝ)) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
  congr 1
  funext x
  rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem bohr_real_eLpNorm_le_from_sq (μ : Measure Ω) (f : Ω → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ) ≤ ENNReal.ofReal (b^2)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal b := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
  rw [ENNReal.rpow_two, ENNReal.rpow_two, bohr_real_eLpNorm_sq, ← ENNReal.ofReal_pow hb]
  exact h

/-- Put the deterministic component and both Gaussian component prices
into one second moment on the original law. The terms may be correlated. -/
theorem bohr_joint_norm_price (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R F G : Ω → ℝ) (hF : Measurable F) (hG : Measurable G)
    (r b c : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hR : ∀ᵐ x ∂μ, 0 ≤ R x ∧ R x ≤ r + F x + G x)
    (hF₂ : (∫⁻ x, ENNReal.ofReal ((F x)^2) ∂μ) ≤ ENNReal.ofReal (b^2))
    (hG₂ : (∫⁻ x, ENNReal.ofReal ((G x)^2) ∂μ) ≤ ENNReal.ofReal (c^2)) :
    (∫⁻ x, ENNReal.ofReal ((R x)^2) ∂μ) ≤ ENNReal.ofReal ((r+b+c)^2) := by
  let base : Ω → ℝ := fun _ => r
  have hbase : eLpNorm base 2 μ = ENNReal.ofReal r := by
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one,
      ← ofReal_norm_eq_enorm, Real.norm_of_nonneg hr]
  have h₁ := bohr_real_eLpNorm_le_from_sq μ F b hb hF₂
  have h₂ := bohr_real_eLpNorm_le_from_sq μ G c hc hG₂
  have hsum : eLpNorm (base+F+G) 2 μ ≤ ENNReal.ofReal (r+b+c) := by
    refine (eLpNorm_add_le (aestronglyMeasurable_const.add hF.aestronglyMeasurable)
      hG.aestronglyMeasurable (by norm_num)).trans ?_
    have h := (eLpNorm_add_le aestronglyMeasurable_const hF.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (add_le_add (le_of_eq hbase) h₁)
    exact (add_le_add h h₂).trans_eq (by rw [ENNReal.ofReal_add (add_nonneg hr hb) hc, ENNReal.ofReal_add hr hb])
  have hnorm : eLpNorm R 2 μ ≤ eLpNorm (base+F+G) 2 μ := by
    apply eLpNorm_mono_ae
    filter_upwards [hR] with x hx
    change ‖R x‖ ≤ ‖r + F x + G x‖
    rw [Real.norm_of_nonneg hx.1, Real.norm_of_nonneg (hx.1.trans hx.2)]
    exact hx.2
  rw [← bohr_real_eLpNorm_sq, ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left' (hnorm.trans hsum) 2

#print axioms bohr_centered_gaussian_square
#print axioms bohr_gaussian_diagonal_max_moment
#print axioms bohr_gaussian_coefficient_price
#print axioms bohr_gaussian_pair_field_price
#print axioms bohr_joint_norm_price

end SixBirdsBH.Replica.Gravitational
