import SixBirdsBH.Replica.CanonicalQJointHeatMoments
import SixBirdsBH.Replica.CanonicalHalfHeatDuhamel
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.ContinuousMap.Compact

/-! Sum the actual synchronized Duhamel moments on the compact
finite-regulator spectral carrier. -/
noncomputable section
open MeasureTheory Set AddCircle

namespace SixBirdsBH.Replica

local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

private def weightedIntegral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (W : C(X, ℂ)) : C(X, ℂ) →L[ℂ] ℂ := by
  let F : C(X, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, W x * f x ∂μ
      map_add' := fun f g => by
        change (∫ x, W x*(f x+g x) ∂μ) = _
        simp only [mul_add]
        exact integral_add ((W.continuous.mul f.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) ((W.continuous.mul g.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => by
        change (∫ x, W x*(c*f x) ∂μ) = c*(∫ x, W x*f x ∂μ)
        simp_rw [mul_left_comm (W _) c]
        exact integral_const_mul _ _ }
  refine F.mkContinuous ‖W‖ ?_
  intro f
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => W x*f x)
    (C := ‖W‖*‖f‖) (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul (W.norm_coe_le_norm x) (f.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))
  simpa only [probReal_univ,mul_one] using h

private theorem weightedIntegral_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (W f : C(X, ℂ)) : weightedIntegral μ W f = ∫ x, W x * f x ∂μ := rfl

private theorem spectral_expansion {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (W L R : C(X, ℂ)) :
    HasSum (fun p : ℕ × ℕ => ∫ z, W z*(R z^p.1/(p.1.factorial:ℂ))*(L z^p.2/(p.2.factorial:ℂ)) ∂μ)
      (∫ z, W z*Complex.exp (R z)*Complex.exp (L z) ∂μ) := by
  let A (P : C(X, ℂ)) (n : ℕ) := ((n.factorial : ℂ)⁻¹) • P^n
  have hA (P : C(X, ℂ)) : Summable (fun n => ‖A P n‖) := NormedSpace.norm_expSeries_summable' P
  have hE (P : C(X, ℂ)) : HasSum (A P) (NormedSpace.exp P) := NormedSpace.exp_series_hasSum_exp' P
  have hs : HasSum (fun p : ℕ × ℕ => A R p.1 * A L p.2) (NormedSpace.exp R * NormedSpace.exp L) := by
    rw [← (hE R).tsum_eq,← (hE L).tsum_eq,tsum_mul_tsum_of_summable_norm (hA R) (hA L)]
    exact (summable_mul_of_summable_norm (hA R) (hA L)).hasSum
  have hPE (P : C(X, ℂ)) (x : X) : NormedSpace.exp P x = Complex.exp (P x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (continuous_eval_const x) P
  have h := hs.mapL (weightedIntegral μ W)
  simpa only [weightedIntegral_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.pow_apply,A,inv_mul_eq_div,hPE,mul_assoc] using h

private theorem half_moment_rotate (lam β Φ : ℝ) (hlam : 0 < lam) (r j : ℕ) :
    let b := β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)
    let S : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ 0 + FreeAlgebra.ι ℝ 1
    let Y : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ 2
    halfDuhamelMoment lam β Φ r j =
      b^r*b^j*(β/lam)^2 * canonicalHeatTrace lam (1/2) (Y*S^j*Y*S^r) := by
  let b := β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)
  let S : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ 0 + FreeAlgebra.ι ℝ 1
  let Y : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ 2
  let c := -β*canonicalHeatInteractionScale lam (1/2)
  let τ := canonicalHeatTrace lam (1/2)
  have hscalar : (b • S)^r*(c • Y)*(b • S)^j*(c • Y) = (b^r*b^j*c^2) • (S^r*(Y*S^j*Y)) := by
    simp only [smul_pow,smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc]
    congr 1
    ring
  have hc : c^2 = (β/lam)^2 := by unfold c; rw [canonical_half_scale]; ring
  change τ ((b • S)^r*(c • Y)*(b • S)^j*(c • Y)) = _
  rw [hscalar,map_smul,smul_eq_mul,hc]
  rw [(canonical_heat_trace_positive_cyclic lam (1/2) hlam (by norm_num)).2.2]

/-- Sum the positive free-heat Duhamel series on the original two-bank
trace before restoring the scalar energy offset. -/
theorem canonical_half_duhamel_spectral_series (lam β Φ u : ℝ) (hlam : 0 < lam) :
    let X := CanonicalQBankPair (2*Real.pi) × CanonicalQBankPair (2*Real.pi)
    let μ := (canonicalQBankPairMeasure (T := 2*Real.pi)).prod canonicalQBankPairMeasure
    let b := β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)
    let W := canonicalQBankTensorWeight (T := 2*Real.pi) lam ((canonicalHeatQ lam)^(1/2 : ℝ))
    HasSum (fun p : ℕ × ℕ => halfDuhamelTerm lam β Φ p.1 p.2 u)
      ((1-u)*(β/lam)^2 * (∫ z : X, W z *
        Complex.exp ((b*(1-u):ℝ) * (canonicalQBankCoordinate lam z.1.2 + canonicalQBankCoordinate lam z.2.2)) *
        Complex.exp ((b*u:ℝ) * (canonicalQBankCoordinate lam z.1.1 + canonicalQBankCoordinate lam z.2.1)) ∂μ).re) := by
  let P := CanonicalQBankPair (2*Real.pi)
  let X := P × P
  let μ : Measure X := (canonicalQBankPairMeasure (T := 2*Real.pi)).prod canonicalQBankPairMeasure
  letI : IsProbabilityMeasure μ := by unfold μ canonicalQBankPairMeasure; infer_instance
  let b := β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)
  let C := (1-u)*(β/lam)^2
  let q := canonicalHeatQ lam
  let r := q^(1/2 : ℝ)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hW := canonical_q_bank_pair_weight_continuous (T := 2*Real.pi) lam r hlam
    (Real.rpow_nonneg (Real.exp_pos _).le _) (Real.rpow_lt_one (Real.exp_pos _).le hq (by norm_num))
  let W : C(X, ℂ) := ⟨canonicalQBankTensorWeight lam r, (hW.comp continuous_fst).mul (hW.comp continuous_snd)⟩
  let A := canonicalQBankCoordinate (T := 2*Real.pi) lam
  have hA : Continuous A := canonical_q_bank_coordinate_continuous lam
  let L : C(X, ℂ) := ⟨fun z => (b*u:ℝ)*(A z.1.1 + A z.2.1),
    continuous_const.mul ((hA.comp (continuous_fst.comp continuous_fst)).add (hA.comp (continuous_fst.comp continuous_snd)))⟩
  let R : C(X, ℂ) := ⟨fun z => (b*(1-u):ℝ)*(A z.1.2 + A z.2.2),
    continuous_const.mul ((hA.comp (continuous_snd.comp continuous_fst)).add (hA.comp (continuous_snd.comp continuous_snd)))⟩
  change HasSum _ (C * (∫ z, W z*Complex.exp (R z)*Complex.exp (L z) ∂μ).re)
  have hs := ((spectral_expansion μ W L R).mapL Complex.reCLM).mul_left C
  apply hs.congr_fun
  intro p
  symm
  have h := canonical_two_insertion_power_spectral (T := 2*Real.pi) lam (1/2) hlam (by norm_num) p.2 p.1
  dsimp only at h
  let I := ∫ z : X, W z*(A z.1.1+A z.2.1)^p.2*(A z.1.2+A z.2.2)^p.1 ∂μ
  change (_ : ℂ) = I at h
  have he : (∫ z, W z*(R z^p.1/(p.1.factorial:ℂ))*(L z^p.2/(p.2.factorial:ℂ)) ∂μ) =
      (((b*(1-u))^p.1*(b*u)^p.2 / ((p.1.factorial:ℝ)*(p.2.factorial:ℝ)) : ℝ) : ℂ) * I := by
    unfold I
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    change (W z*((((b*(1-u):ℝ):ℂ)*(A z.1.2+A z.2.2))^p.1/(p.1.factorial:ℂ)) *
      ((((b*u:ℝ):ℂ)*(A z.1.1+A z.2.1))^p.2/(p.2.factorial:ℂ))) = _
    push_cast
    simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  change C * (∫ z, W z*(R z^p.1/(p.1.factorial:ℂ))*(L z^p.2/(p.2.factorial:ℂ)) ∂μ).re = _
  rw [he,← h,← Complex.ofReal_mul,Complex.ofReal_re,halfDuhamelTerm,half_moment_rotate lam β Φ hlam]
  change _ = (u^p.2*(1-u)^(p.1+1)) * ((b^p.1*b^p.2*(β/lam)^2*_) / _)
  unfold C
  simp only [mul_pow,pow_succ]
  ring

#print axioms canonical_half_duhamel_spectral_series

end SixBirdsBH.Replica
