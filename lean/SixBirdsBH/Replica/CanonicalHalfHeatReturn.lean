import SixBirdsBH.Replica.CanonicalQHalfAngleHeat
import SixBirdsBH.Replica.CanonicalHalfHeatSpectralSeries

/-! Return the original quadratic Gibbs coefficient to the exact
positive-gap edge integral, with its original physical time and units. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SixBirdsBH.Replica

local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

private theorem shifted_spectral_square (lam β Φ u : ℝ) (hlam : 0 < lam) (hΦ : 0 < Φ) :
    let X := CanonicalQBankPair (2*Real.pi) × CanonicalQBankPair (2*Real.pi)
    let μ := (canonicalQBankPairMeasure (T := 2*Real.pi)).prod canonicalQBankPairMeasure
    let b := β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)
    let W := canonicalQBankTensorWeight (T := 2*Real.pi) lam ((canonicalHeatQ lam)^(1/2 : ℝ))
    Real.exp (-β/(Φ*lam^2)) * (∫ z : X, W z *
        Complex.exp ((b*(1-u):ℝ) * (canonicalQBankCoordinate lam z.1.2 + canonicalQBankCoordinate lam z.2.2)) *
        Complex.exp ((b*u:ℝ) * (canonicalQBankCoordinate lam z.1.1 + canonicalQBankCoordinate lam z.2.1)) ∂μ).re =
      (canonicalQHalfCircleHeat lam Φ (β*u) (β*(1-u)))^2 := by
  let P := CanonicalQBankPair (2*Real.pi)
  let M : Measure P := canonicalQBankPairMeasure
  letI : IsFiniteMeasure M := by unfold M canonicalQBankPairMeasure; infer_instance
  let q := canonicalHeatQ lam
  let b := β*Real.sqrt (1-q)/(4*Φ*lam^2)
  let h := -β/(Φ*lam^2)
  let A := canonicalQBankCoordinate (T := 2*Real.pi) lam
  let K := canonicalQBankPairWeight (T := 2*Real.pi) lam (q^(1/2 : ℝ))
  let G := canonicalQHalfCircleIntegrand lam Φ (β*u) (β*(1-u))
  let f (z : P × P) := K z.1*K z.2 *
    Complex.exp ((b*(1-u):ℝ)*(A z.1.2 + A z.2.2))*Complex.exp ((b*u:ℝ)*(A z.1.1 + A z.2.1))
  have he (z : P × P) : (Real.exp h : ℂ)*f z = ((G z.1*G z.2 : ℝ) : ℂ) := by
    have hA (x : CanonicalHalfAngle) : ((A x).re : ℂ) = A x := (canonical_q_bank_coordinate_real lam hlam x).symm
    have hK (z : P) : ((K z).re : ℂ) = K z := (canonical_q_half_pair_weight_real lam hlam z).symm
    have hR : Complex.exp ((b*(1-u):ℝ)*(A z.1.2 + A z.2.2)) =
        (Real.exp (b*(1-u)*((A z.1.2).re + (A z.2.2).re)) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      simp only [hA]
    have hL : Complex.exp ((b*u:ℝ)*(A z.1.1 + A z.2.1)) =
        (Real.exp (b*u*((A z.1.1).re + (A z.2.1).re)) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      simp only [hA]
    unfold f
    rw [hR,hL,← hK z.1,← hK z.2]
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    let E := canonicalQHalfAngleEnergy lam Φ
    change Real.exp h * ((K z.1).re * (K z.2).re *
      Real.exp (b*(1-u)*((A z.1.2).re + (A z.2.2).re)) * Real.exp (b*u*((A z.1.1).re + (A z.2.1).re))) =
      ((K z.1).re * Real.exp (-(β*u)*E z.1.1) * Real.exp (-(β*(1-u))*E z.1.2)) *
        ((K z.2).re * Real.exp (-(β*u)*E z.2.1) * Real.exp (-(β*(1-u))*E z.2.2))
    have hp : h + b*(1-u)*((A z.1.2).re+(A z.2.2).re) + b*u*((A z.1.1).re+(A z.2.1).re) =
        -(β*u)*E z.1.1 + -(β*(1-u))*E z.1.2 + -(β*u)*E z.2.1 + -(β*(1-u))*E z.2.2 := by
      unfold h b E A q canonicalQHalfAngleEnergy
      field_simp [hlam.ne',hΦ.ne']
      ring
    calc
      _ = (K z.1).re*(K z.2).re*Real.exp
          (h+b*(1-u)*((A z.1.2).re+(A z.2.2).re)+b*u*((A z.1.1).re+(A z.2.1).re)) := by
        rw [Real.exp_add,Real.exp_add]
        ring
      _ = _ := by rw [hp,Real.exp_add,Real.exp_add,Real.exp_add]; ring
  have hi : (Real.exp h : ℂ)*(∫ z, f z ∂M.prod M) = ((canonicalQHalfCircleHeat lam Φ (β*u) (β*(1-u)))^2 : ℝ) := by
    rw [← integral_const_mul]
    calc
      _ = ∫ z : P × P, ((G z.1*G z.2 : ℝ) : ℂ) ∂M.prod M := integral_congr_ae (Eventually.of_forall he)
      _ = _ := by
        rw [integral_complex_ofReal (f := fun z : P × P => G z.1*G z.2),integral_prod_mul]
        simp only [canonicalQHalfCircleHeat,G,M,pow_two]
        rfl
  have hre := congrArg Complex.re hi
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hre

private theorem half_second_integrand (lam β Φ u : ℝ) (hlam : 0 < lam) (hβ : 0 < β) (hΦ : 0 < Φ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (Real.exp (-β/(Φ*lam^2))/(canonicalHeatEdgeFactor lam)^2) *
        (∑' p : ℕ × ℕ, ENNReal.ofReal (halfDuhamelTerm lam β Φ p.1 p.2 u)) =
      ENNReal.ofReal ((1-u)*β^2) * (canonicalQHalfHeat lam Φ (β*u) (β*(1-u)))^2 := by
  let B := canonicalHeatEdgeFactor lam
  have hB : 0 < B := by
    have hP := (canonical_heat_pochhammer_range lam hlam).1
    have hq : 0 < 1-canonicalHeatQ lam := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    unfold B canonicalHeatEdgeFactor
    positivity
  let b := β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)
  let P := CanonicalQBankPair (2*Real.pi)
  let μ : Measure (P × P) := (canonicalQBankPairMeasure (T := 2*Real.pi)).prod canonicalQBankPairMeasure
  let I := (∫ z : P × P, canonicalQBankTensorWeight lam ((canonicalHeatQ lam)^(1/2 : ℝ)) z *
    Complex.exp ((b*(1-u):ℝ)*(canonicalQBankCoordinate lam z.1.2 + canonicalQBankCoordinate lam z.2.2)) *
    Complex.exp ((b*u:ℝ)*(canonicalQBankCoordinate lam z.1.1 + canonicalQBankCoordinate lam z.2.1)) ∂μ).re
  let C := canonicalQHalfCircleHeat lam Φ (β*u) (β*(1-u))
  let a := (1-u)*(β/lam)^2/B^2
  have hu₀ : 0 ≤ u := hu.1
  have hu₁ : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  have ha : 0 ≤ a := by unfold a; positivity
  have hC := canonical_q_half_circle_heat_nonneg lam Φ (β*u) (β*(1-u)) hlam hΦ
  have hs : HasSum (fun p : ℕ × ℕ => halfDuhamelTerm lam β Φ p.1 p.2 u) ((1-u)*(β/lam)^2*I) :=
    canonical_half_duhamel_spectral_series lam β Φ u hlam
  have hterm (p : ℕ × ℕ) : 0 ≤ halfDuhamelTerm lam β Φ p.1 p.2 u := by
    unfold halfDuhamelTerm
    have h := half_duhamel_moment_nonneg lam β Φ hlam hβ hΦ p.1 p.2
    positivity
  have hshift : Real.exp (-β/(Φ*lam^2))*I = C^2 := shifted_spectral_square lam β Φ u hlam hΦ
  have hraw : (Real.exp (-β/(Φ*lam^2))/B^2)*((1-u)*(β/lam)^2*I) = a*C^2 := by
    rw [← hshift]
    unfold a
    ring
  have hcoef : a*(lam*B)^2 = (1-u)*β^2 := by
    unfold a
    field_simp [hlam.ne',hB.ne']
  have hC' : ENNReal.ofReal C = ENNReal.ofReal (lam*B) * canonicalQHalfHeat lam Φ (β*u) (β*(1-u)) :=
    canonical_q_half_circle_heat_calibration lam Φ (β*u) (β*(1-u)) hlam hΦ
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm hs.summable,hs.tsum_eq,
    ← ENNReal.ofReal_mul (by positivity),hraw,ENNReal.ofReal_mul ha,ENNReal.ofReal_pow hC,hC',mul_pow,
    ← mul_assoc,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul ha,hcoef]

private theorem scale_time_lintegral (β : ℝ) (hβ : 0 < β) (f : ℝ → ℝ≥0∞) :
    (∫⁻ s in Icc (0 : ℝ) β, f s) =
      ENNReal.ofReal β * ∫⁻ u in Icc (0 : ℝ) 1, f (β*u) := by
  let m (u : ℝ) := β*u
  have hm : MeasurableEmbedding m := (Homeomorph.mulLeft₀ β hβ.ne').isClosedEmbedding.measurableEmbedding
  have hme : ENNReal.ofReal β • Measure.map m volume = volume := by
    simpa only [m,abs_of_pos hβ] using Real.smul_map_volume_mul_left hβ.ne'
  have hpre : m ⁻¹' Icc (0 : ℝ) β = Icc 0 1 := by
    ext u
    change 0 ≤ β*u ∧ β*u ≤ β ↔ 0 ≤ u ∧ u ≤ 1
    exact and_congr (mul_nonneg_iff_of_pos_left hβ)
      (by simpa only [mul_one] using (mul_le_mul_iff_right₀ hβ (b := u) (c := (1 : ℝ))))
  calc
    _ = ∫⁻ s in Icc 0 β, f s ∂(ENNReal.ofReal β • Measure.map m volume) := by rw [hme]
    _ = _ := by
      rw [Measure.restrict_smul,lintegral_smul_measure,hm.restrict_map,hm.lintegral_map,hpre]
      rfl

/-- The quadratic coefficient on the native trace is the exact
two-bank edge integral in physical time. -/
theorem canonical_half_second_eq_physical_duhamel (lam β Φ : ℝ)
    (hlam : 0 < lam) (hβ : 0 < β) (hΦ : 0 < Φ) :
    ENNReal.ofReal (canonicalHalfTwoInsertion lam β Φ) = canonicalQHalfHeatDuhamelIntegral lam β Φ := by
  rw [canonical_half_second_eq_duhamel lam β Φ hlam hβ hΦ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    canonicalQHalfHeatDuhamelIntegral,scale_time_lintegral β hβ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [half_second_integrand lam β Φ u hlam hβ hΦ hu,
    show β-β*u = β*(1-u) by ring,← mul_assoc,← ENNReal.ofReal_mul hβ.le,
    show β*(β*(1-u)) = (1-u)*β^2 by ring]

theorem canonical_half_edge_diverges (β Φ g : ℝ) (hβ : 0 < β) (hΦ : 0 < Φ) (hg : g ≠ 0) :
    Tendsto (fun lam => canonicalEdgeHeat lam (1/2) β Φ g) (𝓝[>] (0 : ℝ)) atTop := by
  have h : Tendsto (fun lam => canonicalHalfTwoInsertion lam β Φ) (𝓝[>] (0 : ℝ)) atTop := by
    apply ENNReal.tendsto_ofReal_nhds_top.mp
    apply (canonical_q_half_duhamel_tendsto_top β Φ hβ hΦ).congr'
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (canonical_half_second_eq_physical_duhamel lam β Φ hlam hβ hΦ).symm
  have hg' : 0 < g^2 := sq_pos_of_ne_zero hg
  apply tendsto_atTop_mono' _ ?_ (h.const_mul_atTop hg')
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with lam hlam
  exact canonical_half_edge_ge_second lam β Φ g hlam.1 hlam.2.le

#print axioms canonical_half_second_eq_physical_duhamel
#print axioms canonical_half_edge_diverges

end SixBirdsBH.Replica
