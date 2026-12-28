import SixBirdsBH.Replica.Gravitational.WallGramSolve
import SixBirdsBH.Replica.Gravitational.WallGramCovariance
import SixBirdsBH.Replica.Gravitational.WallGramWinding
import SixBirdsBH.Replica.Gravitational.WallGramResidual
import SixBirdsBH.Replica.Gravitational.WallGramTrace
import SixBirdsBH.Replica.Gravitational.WallWidthPhysical

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal Topology Interval Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
open BohrBeyRigidity Joint Matrix SixBirdsBH.Replica.Scrambling
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

def physicalDefect {N : Type*} [MeasurableSpace N] (lam b₀ : ℝ) (hl : 0 < lam)
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (P : ℝ → ℝ → ℝ) : ℝ :=
  residualNative lam b₀ hl w l nc P -
    covFunctional lam b₀ (covAngle lam (kernelMul lam P)) -
    traceSplit lam b₀ P -
    windingBlin lam b₀ hl P -
    windingBsq lam b₀ hl P

theorem physicalDefect_feature_bound {lam b₀ : ℝ} {N : Type*} [MeasurableSpace N]
    (hl : 0 < lam) (hb₀ : 0 < b₀) (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l) (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X)) :
    ∃ D_q : ℝ, 0 ≤ D_q ∧ ∀ (j : ℕ) (α : SymPair j),
      |physicalDefect lam b₀ hl w l nc (symFeature lam α)| ≤
        D_q * ((j + 1 : ℕ) : ℝ) ^ 2 := by
  have hC_res_nn : 0 ≤ residualNativeBound lam b₀ := residualNativeBound_nonneg hl hb₀
  obtain ⟨C_cov, hC_cov_nn, hC_cov⟩ := cov_feature_bound hl hb₀
  obtain ⟨T_C, hT_C_nn, hT_C⟩ := trace_split_bound (lam := lam) hl hb₀
  obtain ⟨L₀, hL₀_nn, hL₀⟩ := winding_blin_bound (b₀ := b₀) hl hb₀
  obtain ⟨Q₀, hQ₀_nn, hQ₀⟩ := winding_bsq_bound (b₀ := b₀) hl hb₀
  let D_q := residualNativeBound lam b₀ + C_cov + T_C + L₀ + Q₀
  have hDq_nn : 0 ≤ D_q := by unfold D_q; positivity
  refine ⟨D_q, hDq_nn, fun j α => ?_⟩
  have h1N : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hN2 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hres : |residualNative lam b₀ hl w l nc (symFeature lam α)| ≤
      residualNativeBound lam b₀ * ((j + 1 : ℕ) : ℝ) ^ 2 :=
    (residual_native_feature_bound hl hb₀ w l nc hm hvol hg j α).trans
      (le_mul_of_one_le_right hC_res_nn hN2)
  have hcov := (hC_cov j α).2
  have htr : |traceSplit lam b₀ (symFeature lam α)| ≤ T_C * ((j + 1 : ℕ) : ℝ) ^ 2 := by
    have ht := (hT_C (symFeature lam α) (symFeature_cont lam α).measurable 1 zero_le_one
      (fun x hx => symFeature_abs_le_one hl α (abs_le.mpr hx) (abs_le.mpr hx))).2.2
    rw [one_mul] at ht
    exact ht.trans (le_mul_of_one_le_right hT_C_nn hN2)
  have hblin : |windingBlin lam b₀ hl (symFeature lam α)| ≤ L₀ * ((j + 1 : ℕ) : ℝ) ^ 2 :=
    (hL₀ j α).2.2.2.trans (le_mul_of_one_le_right hL₀_nn hN2)
  have hbsq : |windingBsq lam b₀ hl (symFeature lam α)| ≤ Q₀ * ((j + 1 : ℕ) : ℝ) ^ 2 :=
    (hQ₀ j α).2.2.trans (le_mul_of_one_le_right hQ₀_nn hN2)
  rw [physicalDefect]
  calc |residualNative lam b₀ hl w l nc (symFeature lam α) -
          covFunctional lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) -
          traceSplit lam b₀ (symFeature lam α) -
          windingBlin lam b₀ hl (symFeature lam α) -
          windingBsq lam b₀ hl (symFeature lam α)|
      ≤ |residualNative lam b₀ hl w l nc (symFeature lam α) -
          covFunctional lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) -
          traceSplit lam b₀ (symFeature lam α) -
          windingBlin lam b₀ hl (symFeature lam α)| +
          |windingBsq lam b₀ hl (symFeature lam α)| := abs_sub _ _
    _ ≤ |residualNative lam b₀ hl w l nc (symFeature lam α) -
          covFunctional lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) -
          traceSplit lam b₀ (symFeature lam α)| +
          |windingBlin lam b₀ hl (symFeature lam α)| +
          |windingBsq lam b₀ hl (symFeature lam α)| := by
        linarith [abs_sub
          (residualNative lam b₀ hl w l nc (symFeature lam α) -
            covFunctional lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))) -
            traceSplit lam b₀ (symFeature lam α))
          (windingBlin lam b₀ hl (symFeature lam α))]
    _ ≤ |residualNative lam b₀ hl w l nc (symFeature lam α) -
          covFunctional lam b₀ (covAngle lam (kernelMul lam (symFeature lam α)))| +
          |traceSplit lam b₀ (symFeature lam α)| +
          |windingBlin lam b₀ hl (symFeature lam α)| +
          |windingBsq lam b₀ hl (symFeature lam α)| := by
        linarith [abs_sub
          (residualNative lam b₀ hl w l nc (symFeature lam α) -
            covFunctional lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))))
          (traceSplit lam b₀ (symFeature lam α))]
    _ ≤ |residualNative lam b₀ hl w l nc (symFeature lam α)| +
          |covFunctional lam b₀ (covAngle lam (kernelMul lam (symFeature lam α)))| +
          |traceSplit lam b₀ (symFeature lam α)| +
          |windingBlin lam b₀ hl (symFeature lam α)| +
          |windingBsq lam b₀ hl (symFeature lam α)| := by
        linarith [abs_sub
          (residualNative lam b₀ hl w l nc (symFeature lam α))
          (covFunctional lam b₀ (covAngle lam (kernelMul lam (symFeature lam α))))]
    _ ≤ D_q * ((j + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp only [D_q]
        linarith

def physicalDefectVec {N : Type*} [MeasurableSpace N] (lam b₀ : ℝ) (hl : 0 < lam)
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (j : ℕ) (α : SymPair j) : ℝ :=
  physicalDefect lam b₀ hl w l nc (symFeature lam α)

def physicalSourcePoly {N : Type*} [MeasurableSpace N] (lam b₀ : ℝ) (hl : 0 < lam)
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (j : ℕ) : ℝ → ℝ → ℝ :=
  gramPoly hl j (physicalDefectVec lam b₀ hl w l nc j)

theorem physicalSourcePoly_moment {N : Type*} [MeasurableSpace N] (lam b₀ : ℝ)
    (hl : 0 < lam) (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (j : ℕ) (α : SymPair j) :
    ∫ x, ∫ y, bohrMehlerKernel lam x y * symFeature lam α x y *
        physicalSourcePoly lam b₀ hl w l nc j x y
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) =
      physicalDefect lam b₀ hl w l nc (symFeature lam α) :=
  gramPoly_moment hl j (physicalDefectVec lam b₀ hl w l nc j) α

theorem physicalSourcePoly_measurable {N : Type*} [MeasurableSpace N] (lam b₀ : ℝ)
    (hl : 0 < lam) (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (j : ℕ) :
    Measurable (Function.uncurry (physicalSourcePoly lam b₀ hl w l nc j)) :=
  gramPoly_measurable hl (physicalDefectVec lam b₀ hl w l nc) j

theorem physicalSourcePoly_pairGrowth {lam b₀ : ℝ} {N : Type*} [MeasurableSpace N]
    (hl : 0 < lam) (hb₀ : 0 < b₀) (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l) (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X)) :
    PairGrowth (chamber lam) (physicalSourcePoly lam b₀ hl w l nc) := by
  obtain ⟨D_q, hDq_nn, hDq⟩ := physicalDefect_feature_bound hl hb₀ w l nc hm hvol hg
  exact gramPoly_pairGrowth hl (physicalDefectVec lam b₀ hl w l nc) hDq_nn hDq

theorem physical_gram_width_return {lam b₀ c M : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    {D J₀ j : ℕ → ℕ} (hd : Tendsto D atTop atTop)
    {F : ℕ → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSingletonClass (F i)]
    (hst : Stages c D J₀ j F)
    {W : ℕ → Type*} [∀ i, MeasurableSpace (W i)]
    (μ : ∀ i, Measure (W i)) [∀ i, IsProbabilityMeasure (μ i)]
    (raw : ∀ i, W i → Fin (D i) → ℝ)
    (hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)))
    (slot : ∀ i, W i → Fin (D i) → F i) (hs : ∀ i, Measurable (slot i))
    (q0 : ∀ i, W i → Matrix (Fin (D i)) (Fin (D i)) ℂ) (hq : ∀ i, Measurable (q0 i))
    (hQ : ∀ᶠ i in atTop, ∀ᵐ w ∂μ i, chartCore (slot i w) (q0 i w) (j i) M) :
    Tendsto (fun i => (D i : ℝ) *
      (avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingOne hl p)) atTop (𝓝 0) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p) -
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
        (raw i) (slot i) (q0 i)) atTop (𝓝 0) ∧
    (∃ B : ℝ, ∀ᶠ i in atTop,
      |avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
          (raw i) (slot i) (q0 i) / (D i : ℝ)| ≤ B) ∧
    (∀ᶠ i in atTop, ∀ᵐ X ∂law lam (D i),
      StrictMono (torusSpectrum hl b₀ (wpProfile w l b₀) (D i) X) ∧
      ∀ k, |torusSpectrum hl b₀ (wpProfile w l b₀) (D i) X k| ≤ chamber lam) :=
  physical_width_return hl h₀ hc bey p hΦ hΩ h₁ h₂ w l hm hvol hg
    (physicalSourcePoly lam b₀ hl w l nc)
    (physicalSourcePoly_measurable lam b₀ hl w l nc)
    (physicalSourcePoly_pairGrowth hl h₀ w l nc hm hvol hg)
    hd hst μ raw hraw slot hs q0 hq hQ

theorem physical_gram_width_posterior {lam b₀ c M : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    {D J₀ j : ℕ → ℕ} (hd : Tendsto D atTop atTop)
    {F : ℕ → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSingletonClass (F i)]
    (hst : Stages c D J₀ j F)
    {W : ℕ → Type*} [∀ i, MeasurableSpace (W i)]
    (μ : ∀ i, Measure (W i)) [∀ i, IsProbabilityMeasure (μ i)]
    (raw : ∀ i, W i → Fin (D i) → ℝ)
    (hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)))
    (slot : ∀ i, W i → Fin (D i) → F i) (hs : ∀ i, Measurable (slot i))
    (q0 : ∀ i, W i → Matrix (Fin (D i)) (Fin (D i)) ℂ) (hq : ∀ i, Measurable (q0 i))
    (hQ : ∀ᶠ i in atTop, ∀ᵐ w ∂μ i, chartCore (slot i w) (q0 i w) (j i) M) :
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
        (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i)) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) /
        avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p / leadingOne hl p) -
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
          (raw i) (slot i) (q0 i) / leadingOne hl p) atTop (𝓝 0) :=
  physical_width_posterior hl h₀ hc bey p hΦ hΩ h₁ h₂ hA₀ w l hm hvol hg
    (physicalSourcePoly lam b₀ hl w l nc)
    (physicalSourcePoly_measurable lam b₀ hl w l nc)
    (physicalSourcePoly_pairGrowth hl h₀ w l nc hm hvol hg)
    hd hst μ raw hraw slot hs q0 hq hQ

theorem physical_gram_width_posterior_const {lam b₀ c M Cχ : ℝ}
    (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c) (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    {D J₀ j : ℕ → ℕ} (hd : Tendsto D atTop atTop)
    {F : ℕ → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSingletonClass (F i)]
    (hst : Stages c D J₀ j F)
    {W : ℕ → Type*} [∀ i, MeasurableSpace (W i)]
    (μ : ∀ i, Measure (W i)) [∀ i, IsProbabilityMeasure (μ i)]
    (raw : ∀ i, W i → Fin (D i) → ℝ)
    (hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)))
    (slot : ∀ i, W i → Fin (D i) → F i) (hs : ∀ i, Measurable (slot i))
    (q0 : ∀ i, W i → Matrix (Fin (D i)) (Fin (D i)) ℂ) (hq : ∀ i, Measurable (q0 i))
    (hQ : ∀ᶠ i in atTop, ∀ᵐ w ∂μ i, chartCore (slot i w) (q0 i w) (j i) M)
    (hT : Tendsto (fun i =>
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
        (raw i) (slot i) (q0 i)) atTop (𝓝 Cχ)) :
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
        (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i)) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) /
        avgFirst hl h₀ p (physicalSourcePoly lam b₀ hl w l nc) (μ i)
          (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p / leadingOne hl p)) atTop (𝓝 (Cχ / leadingOne hl p)) :=
  physical_width_posterior_const hl h₀ hc bey p hΦ hΩ h₁ h₂ hA₀ w l hm hvol hg
    (physicalSourcePoly lam b₀ hl w l nc)
    (physicalSourcePoly_measurable lam b₀ hl w l nc)
    (physicalSourcePoly_pairGrowth hl h₀ w l nc hm hvol hg)
    hd hst μ raw hraw slot hs q0 hq hQ hT

#print axioms physicalDefect
#print axioms physicalDefect_feature_bound
#print axioms physicalDefectVec
#print axioms physicalSourcePoly
#print axioms physicalSourcePoly_moment
#print axioms physicalSourcePoly_measurable
#print axioms physicalSourcePoly_pairGrowth
#print axioms physical_gram_width_return
#print axioms physical_gram_width_posterior
#print axioms physical_gram_width_posterior_const

end SixBirdsBH.Replica.Gravitational.WallInverse
