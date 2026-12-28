import SixBirdsBH.Replica.Gravitational.WallEmitterSource
import SixBirdsBH.Replica.Gravitational.WallEmitterTick
import SixBirdsBH.Replica.Gravitational.BohrKernelAndMomentReturn

/-!
# Pre-Connectivity Instrument Identification and Scaled Connectivity Error

1. On any simple-spectrum chamber-bounded realization, identifies the pre-connectivity
   infinitesimal tagged rates `instOneRate` and `instTwoRate` of `emitterCouplingPre`
   and `gibbsDensity` identically with `placedSingle / D` and `placedDouble / D`
   (via `bohr_simple_one_and_two_tag_rates`, `pairAmp_symm`, `blockFrameConj_normSq_eq`,
   `rankEquiv`, and `triple_weight`).
2. Bounds the actual connectivity perturbation `e^{-D} ζ / D` (from `fullPhysMat_offDiag_entry`)
   using `|‖z + e‖² - ‖z‖²| ≤ 2 ‖e‖ ‖z‖ + ‖e‖²`, single telescoping of the two intensity
   factors, Young's inequality to fourth powers, and `pairAmp_fourth_moment_bound`, yielding
   `|A_D - avgFirst_D| + |Q_D - avgSecond_D| ≤ emitterConnConst * D * exp (-D)`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Replica.Gravitational SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

private local instance instMeasurableSpaceMatrixComplex_emitterRates {I : Type*} :
    MeasurableSpace (Matrix I I ℂ) := borel _
private local instance instBorelSpaceMatrixComplex_emitterRates {I : Type*} :
    BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
private local instance instCompactSpaceUnitaryGroup_emitterRates {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
private local instance instIsProbFrameHaar_emitterRates {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
private local instance instMeasurableSpacePerm_emitterRates {D : ℕ} :
    MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
private local instance instMeasurableSingletonPerm_emitterRates {D : ℕ} :
    MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

/-! ### Section 1: Pointwise Pre-Connectivity Identification -/

section PreConnectivity

private theorem emissionBath_eq_zero_of_nonpos {Ω ω : ℝ} (hω : ¬ 0 < ω) :
    emissionBath Ω ω = 0 := by
  unfold emissionBath
  rw [max_eq_right (not_lt.mp hω), zero_div]

private theorem emissionBath_nonneg {Ω ω : ℝ} (hΩ : 0 < Ω) : 0 ≤ emissionBath Ω ω := by
  unfold emissionBath
  exact div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))

private theorem emissionBath_le_one {Ω ω : ℝ} (hΩ : 0 < Ω) : emissionBath Ω ω ≤ 1 := by
  unfold emissionBath
  exact (div_le_one (add_pos_of_pos_of_nonneg hΩ (le_max_right _ _))).mpr (by linarith [le_max_right ω 0])

/-- Exact pointwise identification of the pre-connectivity one-tag infinitesimal rate
with `placedSingle / D` on any simple-spectrum chamber-bounded realization. -/
theorem instOneRate_pre_eq_placedSingle {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    {P : ℕ → ℝ → ℝ → ℝ} (hP : ∀ n x y, P n y x = P n x y)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    {D : ℕ} (hD : 0 < D) {C : Type*} [Fintype C] [DecidableEq C] {M : ℝ} (sl : Fin D → C)
    (X w : Fin D → ℝ) (hmono : StrictMono w) (hch : ∀ k, |w k| ≤ chamber lam)
    (V : Joint.Frames (FibreOf sl)) (Z_pair : Fin D × Fin D → ℝ)
    (Q : Matrix (Fin D) (Fin D) ℂ) (hcore : Joint.Core (asBlocks sl Q) (D : ℝ) M) :
    instOneRate (emitterEnergy p lam w) (emitterCouplingPre hl h₀ P sl X w V Z_pair Q)
      p.coupling p.Ω p.χ₁ (gibbsDensity p lam hD w).matrix =
      placedSingle hl h₀ p P X w sl Q (Z_pair, V) / (D : ℝ) := by
  have hinj := emitterEnergy_injective hl hΦ hmono
  have h1 := (bohr_simple_one_and_two_tag_rates (emitterEnergy p lam w) hinj
    (emitterCouplingPre hl h₀ P sl X w V Z_pair Q) p.coupling p.Ω hΩ p.χ₁ p.χ₂ (gibbsPop p lam w)).1
  change instOneRate _ _ _ _ _ _ = _ at h1
  dsimp only [gibbsDensity]
  rw [h1]
  unfold placedSingle
  simp_rw [Finset.sum_div]
  rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; subst hi; subst hj
  have hri : rankEquiv sl ⟨sl i, ⟨i, rfl⟩⟩ = i := rfl
  have hrj : rankEquiv sl ⟨sl j, ⟨j, rfl⟩⟩ = j := rfl
  rw [hri, hrj]
  by_cases hdrop : 0 < emitterEnergy p lam w i - emitterEnergy p lam w j
  · have hij : i ≠ j := fun h => by subst h; linarith
    rw [if_pos hdrop, emitterCouplingPre_normSq_eq hl h₀ hP sl X w V Z_pair Q hcore hij (hch i) (hch j)]
    unfold chartSingle incoming weightTag priceFactor gibbsPop emitterEnergy
    rw [hri, hrj]
    ring
  · rw [if_neg hdrop]
    unfold emitterEnergy at hdrop
    unfold chartSingle incoming weightTag
    dsimp only
    rw [hri, hrj, emissionBath_eq_zero_of_nonpos hdrop]
    ring

/-- Exact pointwise identification of the pre-connectivity two-tag infinitesimal rate
with `placedDouble / D` on any simple-spectrum chamber-bounded realization. -/
theorem instTwoRate_pre_eq_placedDouble {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    {P : ℕ → ℝ → ℝ → ℝ} (hP : ∀ n x y, P n y x = P n x y)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    {D : ℕ} (hD : 0 < D) {C : Type*} [Fintype C] [DecidableEq C] {M : ℝ} (sl : Fin D → C)
    (X w : Fin D → ℝ) (hmono : StrictMono w) (hch : ∀ k, |w k| ≤ chamber lam)
    (V : Joint.Frames (FibreOf sl)) (Z_pair : Fin D × Fin D → ℝ)
    (Q : Matrix (Fin D) (Fin D) ℂ) (hcore : Joint.Core (asBlocks sl Q) (D : ℝ) M) :
    instTwoRate (emitterEnergy p lam w) (emitterCouplingPre hl h₀ P sl X w V Z_pair Q)
      p.coupling p.Ω p.χ₁ p.χ₂ (gibbsDensity p lam hD w).matrix =
      placedDouble hl h₀ p P X w sl Q (Z_pair, V) / (D : ℝ) := by
  have hinj := emitterEnergy_injective hl hΦ hmono
  have h2 := (bohr_simple_one_and_two_tag_rates (emitterEnergy p lam w) hinj
    (emitterCouplingPre hl h₀ P sl X w V Z_pair Q) p.coupling p.Ω hΩ p.χ₁ p.χ₂ (gibbsPop p lam w)).2
  change instTwoRate _ _ _ _ _ _ _ = _ at h2
  dsimp only [gibbsDensity]
  rw [h2, Finset.sum_comm]
  unfold placedDouble Joint.twice
  simp_rw [Finset.sum_div]
  rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sw _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
  subst hi; subst hj; subst hk
  have hri : rankEquiv sl ⟨sl i, ⟨i, rfl⟩⟩ = i := rfl
  have hrj : rankEquiv sl ⟨sl j, ⟨j, rfl⟩⟩ = j := rfl
  have hrk : rankEquiv sl ⟨sl k, ⟨k, rfl⟩⟩ = k := rfl
  rw [hri, hrj, hrk]
  have hfw : Joint.filterWeight (chartEnergy w p (rankEquiv sl) lam)
      (placedBare hl h₀ p P X w sl Z_pair) p.Ω (fun _ => 1) (fun _ => 1)
      (sl j) ⟨j, rfl⟩ (sl i) (sl k) ⟨i, rfl⟩ ⟨k, rfl⟩ =
      chartTriple w p (rankEquiv sl) lam (sl j) ⟨j, rfl⟩ (sl i) (sl k) ⟨i, rfl⟩ ⟨k, rfl⟩ *
        (placedSquare hl h₀ P X w i j Z_pair * placedSquare hl h₀ P X w j k Z_pair) := by
    unfold chartTriple Joint.filterWeight Joint.physical placedBare
    dsimp only; ring
  rw [hfw, triple_weight]
  by_cases hdrop : 0 < emitterEnergy p lam w i - emitterEnergy p lam w j ∧
      0 < emitterEnergy p lam w j - emitterEnergy p lam w k
  · have hij : i ≠ j := fun h => by subst h; linarith
    have hjk : j ≠ k := fun h => by subst h; linarith
    rw [if_pos hdrop,
      emitterCouplingPre_normSq_eq hl h₀ hP sl X w V Z_pair Q hcore hij (hch i) (hch j),
      emitterCouplingPre_normSq_eq hl h₀ hP sl X w V Z_pair Q hcore hjk (hch j) (hch k)]
    unfold incoming outgoing weightTag priceFactor gibbsPop emitterEnergy
    rw [hri, hrj, hrk]
    ring
  · rw [if_neg hdrop]
    unfold emitterEnergy at hdrop
    unfold incoming outgoing weightTag
    dsimp only
    rw [hri, hrj, hrk]
    by_cases h1 : 0 < WallInverse.energy p lam (w i) - WallInverse.energy p lam (w j)
    · have h2' : ¬ 0 < WallInverse.energy p lam (w j) - WallInverse.energy p lam (w k) := fun h => hdrop ⟨h1, h⟩
      rw [emissionBath_eq_zero_of_nonpos h2']; ring
    · rw [emissionBath_eq_zero_of_nonpos h1]; ring

end PreConnectivity

/-! ### Section 2: Elementary Connectivity Perturbation Bounds -/

section ConnectivityBounds

/-- Exact pointwise algebraic bound `|‖z + e‖² - ‖z‖²| ≤ 2 ‖e‖ ‖z‖ + ‖e‖²`. -/
theorem abs_normSq_add_sub (z e : ℂ) :
    |Complex.normSq (z + e) - Complex.normSq z| ≤ 2 * ‖e‖ * ‖z‖ + ‖e‖ ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h1 : ‖z + e‖ ≤ ‖z‖ + ‖e‖ := norm_add_le z e
  have h2 : ‖z‖ ≤ ‖z + e‖ + ‖e‖ := by simpa using norm_sub_le (z + e) e
  exact abs_le.mpr ⟨by nlinarith [norm_nonneg z, norm_nonneg e],
    by nlinarith [norm_nonneg z, norm_nonneg e]⟩

private theorem one_factor_diff_le {z e : ℂ} {err sc : ℝ}
    (herr_nn : 0 ≤ err) (he : ‖e‖ ≤ err) (herr_le : err ≤ 2 * sc) :
    |Complex.normSq (z + e) - Complex.normSq z| ≤
      err * (2 + 2 * sc) * (1 + ‖z‖ ^ 4) := by
  have hz := norm_nonneg z
  have hsc : 0 ≤ sc := by linarith
  have h1 := abs_normSq_add_sub z e
  have hu2 : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 4 := by nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
  have hu : ‖z‖ ≤ 1 + ‖z‖ ^ 4 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  have he2 : ‖e‖ ^ 2 ≤ err * (2 * sc) := by nlinarith [norm_nonneg e]
  have hez : ‖e‖ * ‖z‖ ≤ err * (1 + ‖z‖ ^ 4) := mul_le_mul he hu hz herr_nn
  have he4 : 0 ≤ err * (2 * sc) * ‖z‖ ^ 4 := by positivity
  nlinarith

private theorem two_factor_diff_le {z₁ e₁ z₂ e₂ : ℂ} {err sc : ℝ}
    (herr_nn : 0 ≤ err) (he₁ : ‖e₁‖ ≤ err) (he₂ : ‖e₂‖ ≤ err) (herr_le : err ≤ 2 * sc) :
    |Complex.normSq (z₁ + e₁) * Complex.normSq (z₂ + e₂) - Complex.normSq z₁ * Complex.normSq z₂| ≤
      err * (2 + 12 * sc + 16 * sc ^ 2 + 8 * sc ^ 3) * (1 + ‖z₁‖ ^ 4 + ‖z₂‖ ^ 4) := by
  set u := ‖z₁‖; set v := ‖z₂‖
  have hu : 0 ≤ u := norm_nonneg z₁
  have hv : 0 ≤ v := norm_nonneg z₂
  have hsc : 0 ≤ sc := by linarith
  have hsq1 : Complex.normSq z₁ = u ^ 2 := Complex.normSq_eq_norm_sq z₁
  have hsq2 : Complex.normSq z₂ = v ^ 2 := Complex.normSq_eq_norm_sq z₂
  have hd1 : |Complex.normSq (z₁ + e₁) - u ^ 2| ≤ err * (2 * u + 2 * sc) := by
    rw [← hsq1]; exact (abs_normSq_add_sub z₁ e₁).trans (by nlinarith [norm_nonneg e₁])
  have hd2 : |Complex.normSq (z₂ + e₂) - v ^ 2| ≤ err * (2 * v + 2 * sc) := by
    rw [← hsq2]; exact (abs_normSq_add_sub z₂ e₂).trans (by nlinarith [norm_nonneg e₂])
  have htel : Complex.normSq (z₁ + e₁) * Complex.normSq (z₂ + e₂) - u ^ 2 * v ^ 2 =
      (Complex.normSq (z₁ + e₁) - u ^ 2) * v ^ 2 +
      u ^ 2 * (Complex.normSq (z₂ + e₂) - v ^ 2) +
      (Complex.normSq (z₁ + e₁) - u ^ 2) * (Complex.normSq (z₂ + e₂) - v ^ 2) := by ring
  rw [hsq1, hsq2, htel]
  have htri : |(Complex.normSq (z₁ + e₁) - u ^ 2) * v ^ 2 +
      u ^ 2 * (Complex.normSq (z₂ + e₂) - v ^ 2) +
      (Complex.normSq (z₁ + e₁) - u ^ 2) * (Complex.normSq (z₂ + e₂) - v ^ 2)| ≤
      |Complex.normSq (z₁ + e₁) - u ^ 2| * v ^ 2 +
      u ^ 2 * |Complex.normSq (z₂ + e₂) - v ^ 2| +
      |Complex.normSq (z₁ + e₁) - u ^ 2| * |Complex.normSq (z₂ + e₂) - v ^ 2| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    · rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    · rw [abs_mul]
  have ht1 : |Complex.normSq (z₁ + e₁) - u ^ 2| * v ^ 2 ≤ err * (2 * u + 2 * sc) * v ^ 2 :=
    mul_le_mul_of_nonneg_right hd1 (sq_nonneg v)
  have ht2 : u ^ 2 * |Complex.normSq (z₂ + e₂) - v ^ 2| ≤ u ^ 2 * (err * (2 * v + 2 * sc)) :=
    mul_le_mul_of_nonneg_left hd2 (sq_nonneg u)
  have ht3 : |Complex.normSq (z₁ + e₁) - u ^ 2| * |Complex.normSq (z₂ + e₂) - v ^ 2| ≤
      (err * (2 * u + 2 * sc)) * (err * (2 * v + 2 * sc)) :=
    mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
  have hy_u2 : u ^ 2 ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
  have hy_v2 : v ^ 2 ≤ 1 + v ^ 4 := by nlinarith [sq_nonneg (v ^ 2 - 1)]
  have hy_u : u ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u - 1), hy_u2]
  have hy_v : v ≤ 1 + v ^ 4 := by nlinarith [sq_nonneg (v - 1), hy_v2]
  have hy_uv2 : 2 * u * v ^ 2 ≤ 1 + u ^ 4 + v ^ 4 := by nlinarith [sq_nonneg (u - v ^ 2), hy_u2]
  have hy_u2v : 2 * u ^ 2 * v ≤ 1 + u ^ 4 + v ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - v), hy_v2]
  have hy_uv : u * v ≤ 1 + u ^ 4 + v ^ 4 := by nlinarith [sq_nonneg (u - v), hy_u2, hy_v2]
  have h1s : (2 * u + 2 * sc) * v ^ 2 ≤ (1 + 2 * sc) * (1 + u ^ 4 + v ^ 4) := by
    have : (2 * u + 2 * sc) * v ^ 2 = 2 * u * v ^ 2 + 2 * sc * v ^ 2 := by ring
    rw [this]; nlinarith [pow_nonneg hu 4, pow_nonneg hv 4]
  have h2s : u ^ 2 * (2 * v + 2 * sc) ≤ (1 + 2 * sc) * (1 + u ^ 4 + v ^ 4) := by
    have : u ^ 2 * (2 * v + 2 * sc) = 2 * u ^ 2 * v + 2 * sc * u ^ 2 := by ring
    rw [this]; nlinarith [pow_nonneg hu 4, pow_nonneg hv 4]
  have hprod_le : (2 * u + 2 * sc) * (2 * v + 2 * sc) ≤
      (4 + 8 * sc + 4 * sc ^ 2) * (1 + u ^ 4 + v ^ 4) := by
    have : (2 * u + 2 * sc) * (2 * v + 2 * sc) = 4 * (u * v) + 4 * sc * u + 4 * sc * v + 4 * sc ^ 2 := by ring
    rw [this]; nlinarith [pow_nonneg hu 4, pow_nonneg hv 4]
  have ht3' : (err * (2 * u + 2 * sc)) * (err * (2 * v + 2 * sc)) ≤
      err * (8 * sc + 16 * sc ^ 2 + 8 * sc ^ 3) * (1 + u ^ 4 + v ^ 4) := by
    calc (err * (2 * u + 2 * sc)) * (err * (2 * v + 2 * sc))
        = err * (err * ((2 * u + 2 * sc) * (2 * v + 2 * sc))) := by ring
      _ ≤ err * ((2 * sc) * ((4 + 8 * sc + 4 * sc ^ 2) * (1 + u ^ 4 + v ^ 4))) := by gcongr
      _ = _ := by ring
  nlinarith

/-- Explicit dimension-independent constant for the scaled connectivity error. -/
def emitterConnConst (lam b₀ : ℝ) (hl : 0 < lam) (h₀ : 0 < b₀)
    (p : Tags) (M₁ M₂ M_G M_ceil C_all : ℝ) : ℝ :=
  let sc := |selectedBohrCouplingScale (canonicalHeatQ lam)|
  let A := sc * M_G * Real.sqrt M_ceil
  let C_pa4 := 8 * (2 * (1 + C_all)) ^ 4 + 384 * varianceBill hl b₀ ^ 2
  let M_pre4 := A ^ 4 * C_pa4
  let K₁ := 2 * sc * (2 + 2 * sc)
  let K₂ := 2 * sc * (2 + 12 * sc + 16 * sc ^ 2 + 8 * sc ^ 3)
  p.coupling ^ 2 * M₁ * K₁ * (1 + M_pre4) +
    p.coupling ^ 4 * M₁ * M₂ * K₂ * (1 + 2 * M_pre4)

theorem emitterConnConst_nonneg (lam b₀ : ℝ) (hl : 0 < lam) (h₀ : 0 < b₀)
    (p : Tags) {M₁ M₂ M_G M_ceil C_all : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hMG : 0 ≤ M_G)
    (hCa : 0 ≤ C_all) :
    0 ≤ emitterConnConst lam b₀ hl h₀ p M₁ M₂ M_G M_ceil C_all := by
  unfold emitterConnConst; positivity

private theorem norm_emitterCouplingPre_le {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M_G M_ceil : ℝ} (sl : Fin D → C) (X w : Fin D → ℝ) (V : Joint.Frames (FibreOf sl))
    (Z_pair : Fin D × Fin D → ℝ) (Q : Matrix (Fin D) (Fin D) ℂ)
    (hcore : Joint.Core (asBlocks sl Q) (D : ℝ) M_ceil)
    (hG : ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      0 ≤ nativeGKernel lam x y ∧ nativeGKernel lam x y ≤ M_G)
    {j i : Fin D} (hji : j ≠ i) (hwj : |w j| ≤ chamber lam) (hwi : |w i| ≤ chamber lam) :
    ‖emitterCouplingPre hl h₀ P sl X w V Z_pair Q j i‖ ≤
      (|selectedBohrCouplingScale (canonicalHeatQ lam)| * M_G * Real.sqrt M_ceil) *
        |pairAmp hl h₀ P X w Z_pair j i| := by
  unfold emitterCouplingPre selectedBohrCoupling fullPhysLin offDiagMat
  simp only [Matrix.smul_apply, smul_eq_mul, hji, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hG1 := hG _ _ hwj hwi
  have hB1 := blockFrameConj_entry_norm_le sl V Q hcore j i
  rw [abs_of_nonneg hG1.1]
  simp only [mul_assoc]
  exact le_trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul hG1.2 (mul_le_mul_of_nonneg_left hB1 (abs_nonneg _))
        (by positivity) (hG1.1.trans hG1.2))
      (abs_nonneg _))
    (le_of_eq (by ring))

private theorem integral_field_fst {D : ℕ} {f : (Fin D × Fin D → ℝ) → ℝ}
    (hf : Integrable f (SoftClock.iid (Fin D × Fin D))) :
    (∫ fld : FieldSpace D, f fld.1 ∂fieldMeasure D) =
      ∫ Z, f Z ∂SoftClock.iid (Fin D × Fin D) := by
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D)) := by unfold SoftClock.iid; infer_instance
  haveI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  unfold fieldMeasure
  rw [integral_prod _ (hf.comp_fst _)]; simp only [integral_const, probReal_univ, one_smul]

private theorem trace_re_measurable_r {I : Type*} [Fintype I] :
    Measurable (fun A : Matrix I I ℂ => A.trace.re) :=
  let hc : Continuous (fun A : Matrix I I ℂ => A.trace.re) :=
    Complex.continuous_re.comp (continuous_finset_sum _ fun i _ =>
      (continuous_id : Continuous (id : Matrix I I ℂ → Matrix I I ℂ)).matrix_elem i i)
  hc.measurable

/-- Fixed-`(X, U₀, perm)` Fubini identity equating the `(V, fld)`-integral of `placedSingle / D`
with `rateA`, and `placedDouble / D` with `rateQ`, together with integrability. -/
private theorem pre_integrals_eq_rateA_rateQ {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n x y, P n y x = P n x y)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω) (hm₁ : Measurable p.χ₁) (hm₂ : Measurable p.χ₂)
    {M₁ M₂ M_G M_ceil C_all : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hMG : 0 ≤ M_G) (hCa : 0 ≤ C_all)
    (hG : ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      0 ≤ nativeGKernel lam x y ∧ nativeGKernel lam x y ≤ M_G)
    (hb₁ : ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |p.χ₁ (WallInverse.energy p lam x - WallInverse.energy p lam y)| ≤ M₁)
    (hb₂ : ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |p.χ₂ (WallInverse.energy p lam x - WallInverse.energy p lam y)| ≤ M₂)
    {D : ℕ} (hD : 0 < D) {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (X w : Fin D → ℝ) (hmono : StrictMono w) (hch : ∀ k, |w k| ≤ chamber lam)
    (hwind : ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |wind lam (sourceImage lam b₀) X x y| ≤ C_all)
    (hscale : ∀ i j, |pairAmpScale hl h₀ P w i j| ≤ 2)
    (Q : Matrix (Fin D) (Fin D) ℂ) (hcore : Joint.Core (asBlocks sl Q) (D : ℝ) M_ceil)
    (hm_O_Vf : Measurable (fun p' : Joint.Frames (FibreOf sl) × FieldSpace D =>
      emitterCoupling hl h₀ P hD sl X w p'.1 p'.2 Q)) :
    let sc := |selectedBohrCouplingScale (canonicalHeatQ lam)|
    let A := sc * M_G * Real.sqrt M_ceil
    let C_pa4 := 8 * (2 * (1 + C_all)) ^ 4 + 384 * varianceBill hl b₀ ^ 2
    let M_pre4 := A ^ 4 * C_pa4
    let K₁ := 2 * sc * (2 + 2 * sc)
    let K₂ := 2 * sc * (2 + 12 * sc + 16 * sc ^ 2 + 8 * sc ^ 3)
    |rateA hl h₀ p P X w sl Q| ≤ p.coupling ^ 2 * M₁ * (D : ℝ) * (1 + M_pre4) ∧
    |rateQ hl h₀ p P X w sl Q| ≤ p.coupling ^ 4 * M₁ * M₂ * (D : ℝ) ^ 2 * (1 + 2 * M_pre4) ∧
    |(∫ V, (∫ fld, instOneRate (emitterEnergy p lam w)
        (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω p.χ₁
        (gibbsDensity p lam hD w).matrix ∂fieldMeasure D) ∂Joint.joint (FibreOf sl)) -
      rateA hl h₀ p P X w sl Q| ≤
      p.coupling ^ 2 * M₁ * K₁ * (1 + M_pre4) * Real.exp (-(D : ℝ)) ∧
    |(∫ V, (∫ fld, instTwoRate (emitterEnergy p lam w)
        (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω p.χ₁ p.χ₂
        (gibbsDensity p lam hD w).matrix ∂fieldMeasure D) ∂Joint.joint (FibreOf sl)) -
      rateQ hl h₀ p P X w sl Q| ≤
      p.coupling ^ 4 * M₁ * M₂ * K₂ * (1 + 2 * M_pre4) * (D : ℝ) * Real.exp (-(D : ℝ)) := by
  haveI : IsProbabilityMeasure (Joint.joint (FibreOf sl)) := by
    unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D × Fin D)) := by unfold SoftClock.iid; infer_instance
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D)) := by unfold SoftClock.iid; infer_instance
  haveI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  haveI : IsProbabilityMeasure (fieldMeasure D) := fieldMeasure_isProbability D
  set sc := |selectedBohrCouplingScale (canonicalHeatQ lam)|
  set A := sc * M_G * Real.sqrt M_ceil
  set C_pa4 := 8 * (2 * (1 + C_all)) ^ 4 + 384 * varianceBill hl b₀ ^ 2
  set M_pre4 := A ^ 4 * C_pa4
  set K₁ := 2 * sc * (2 + 2 * sc)
  set K₂ := 2 * sc * (2 + 12 * sc + 16 * sc ^ 2 + 8 * sc ^ 3)
  set err := 2 * sc * Real.exp (-(D : ℝ)) / (D : ℝ)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hsc_nn : 0 ≤ sc := abs_nonneg _
  have herr_nn : 0 ≤ err := by positivity
  have herr_le : err ≤ 2 * sc := by
    have hexp : Real.exp (-(D : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc err = 2 * sc * (Real.exp (-(D : ℝ)) / (D : ℝ)) := by ring
      _ ≤ 2 * sc * 1 := by gcongr; exact (div_le_one hDpos).mpr (hexp.trans hDge1)
      _ = 2 * sc := mul_one _
  have hA_nn : 0 ≤ A := by positivity
  have hCpa4_nn : 0 ≤ C_pa4 := by positivity
  have hMpre4_nn : 0 ≤ M_pre4 := by positivity
  have hinj := emitterEnergy_injective hl hΦ hmono
  have hpa_m : ∀ j i : Fin D,
      Integrable (fun Z_pair => |pairAmp hl h₀ P X w Z_pair j i| ^ 4) (SoftClock.iid (Fin D × Fin D)) ∧
      (∫ Z_pair, |pairAmp hl h₀ P X w Z_pair j i| ^ 4 ∂SoftClock.iid (Fin D × Fin D)) ≤ C_pa4 := fun j i => by
    have h := pairAmp_fourth_moment_bound hl h₀ P hD X w j i hCa (hwind _ _ (hch j) (hch i)) (hscale j i)
    exact ⟨h.2.1, h.2.2⟩
  have hpa_meas : ∀ j i : Fin D, Measurable (fun Z_pair => pairAmp hl h₀ P X w Z_pair j i) := fun j i => by
    unfold pairAmp sampleField
    refine measurable_const.mul (measurable_const.add (Measurable.div_const ?_ _))
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  have hpre_i4 : ∀ V Z_pair (j i : Fin D), j ≠ i →
      ‖emitterCouplingPre hl h₀ P sl X w V Z_pair Q j i‖ ≤ A * |pairAmp hl h₀ P X w Z_pair j i| :=
    fun V Z_pair j i hji => norm_emitterCouplingPre_le hl h₀ P sl X w V Z_pair Q hcore hG hji (hch j) (hch i)
  have hpre_sq_le : ∀ V Z_pair (j i : Fin D), j ≠ i →
      Complex.normSq (emitterCouplingPre hl h₀ P sl X w V Z_pair Q j i) ≤
        1 + A ^ 4 * |pairAmp hl h₀ P X w Z_pair j i| ^ 4 := fun V Z_pair j i hji => by
    rw [Complex.normSq_eq_norm_sq]
    have h1 := hpre_i4 V Z_pair j i hji
    have h4 : ‖emitterCouplingPre hl h₀ P sl X w V Z_pair Q j i‖ ^ 4 ≤
        A ^ 4 * |pairAmp hl h₀ P X w Z_pair j i| ^ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans_eq (mul_pow _ _ 4)
    nlinarith only [sq_nonneg (‖emitterCouplingPre hl h₀ P sl X w V Z_pair Q j i‖ ^ 2 - 1), h4]
  have hpre_4_le : ∀ V Z_pair (j i : Fin D), j ≠ i →
      ‖emitterCouplingPre hl h₀ P sl X w V Z_pair Q j i‖ ^ 4 ≤
        A ^ 4 * |pairAmp hl h₀ P X w Z_pair j i| ^ 4 := fun V Z_pair j i hji =>
    (pow_le_pow_left₀ (norm_nonneg _) (hpre_i4 V Z_pair j i hji) 4).trans_eq (mul_pow _ _ 4)
  let b1 (Z_pair : Fin D × Fin D → ℝ) : ℝ :=
    ∑ i : Fin D, gibbsPop p lam w i * ∑ j : Fin D, (1 + A ^ 4 * |pairAmp hl h₀ P X w Z_pair j i| ^ 4)
  let b2 (Z_pair : Fin D × Fin D → ℝ) : ℝ :=
    ∑ i : Fin D, gibbsPop p lam w i * ∑ j : Fin D, ∑ k : Fin D,
      (1 + A ^ 4 * |pairAmp hl h₀ P X w Z_pair j i| ^ 4 + A ^ 4 * |pairAmp hl h₀ P X w Z_pair k j| ^ 4)
  have hb1_i : Integrable b1 (SoftClock.iid (Fin D × Fin D)) :=
    integrable_finset_sum _ fun i _ => (integrable_finset_sum _ fun j _ =>
      (integrable_const 1).add ((hpa_m j i).1.const_mul (A ^ 4))).const_mul _
  have hb2_i : Integrable b2 (SoftClock.iid (Fin D × Fin D)) :=
    integrable_finset_sum _ fun i _ => (integrable_finset_sum _ fun j _ =>
      integrable_finset_sum _ fun k _ =>
        ((integrable_const 1).add ((hpa_m j i).1.const_mul (A ^ 4))).add
          ((hpa_m k j).1.const_mul (A ^ 4))).const_mul _
  have hb1_int : (∫ Z, b1 Z ∂SoftClock.iid (Fin D × Fin D)) ≤ (D : ℝ) * (1 + M_pre4) := by
    dsimp only [b1]
    have hbi : ∀ i : Fin D, Integrable (fun Z : Fin D × Fin D → ℝ => gibbsPop p lam w i *
        ∑ j : Fin D, (1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4)) (SoftClock.iid (Fin D × Fin D)) := fun i =>
      (integrable_finset_sum _ fun j _ => (integrable_const 1).add ((hpa_m j i).1.const_mul (A ^ 4))).const_mul _
    rw [integral_finset_sum _ fun i _ => hbi i]
    have hinner : ∀ i : Fin D, (∫ Z, ∑ j : Fin D, (1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4)
        ∂SoftClock.iid (Fin D × Fin D)) ≤ (D : ℝ) * (1 + M_pre4) := fun i => by
      have hbj : ∀ j : Fin D, Integrable (fun Z : Fin D × Fin D → ℝ =>
          1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4) (SoftClock.iid (Fin D × Fin D)) := fun j =>
        (integrable_const 1).add ((hpa_m j i).1.const_mul (A ^ 4))
      rw [integral_finset_sum _ fun j _ => hbj j]
      calc ∑ j : Fin D, ∫ Z, (1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4) ∂SoftClock.iid (Fin D × Fin D)
          ≤ ∑ _j : Fin D, (1 + M_pre4) := Finset.sum_le_sum fun j _ => by
              rw [integral_add (integrable_const 1) ((hpa_m j i).1.const_mul (A ^ 4)),
                integral_const, probReal_univ, one_smul, integral_const_mul]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hpa_m j i).2 (pow_nonneg hA_nn 4))
        _ = (D : ℝ) * (1 + M_pre4) := by simp [nsmul_eq_mul]; ring
    calc ∑ i : Fin D, ∫ Z, gibbsPop p lam w i *
            ∑ j : Fin D, (1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4) ∂SoftClock.iid (Fin D × Fin D)
        ≤ ∑ i : Fin D, gibbsPop p lam w i * ((D : ℝ) * (1 + M_pre4)) := Finset.sum_le_sum fun i _ => by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hinner i) (gibbsPop_nonneg p lam hD w i)
      _ = (D : ℝ) * (1 + M_pre4) := by rw [← Finset.sum_mul, gibbsPop_sum_one p lam hD w, one_mul]
  have hb2_int : (∫ Z, b2 Z ∂SoftClock.iid (Fin D × Fin D)) ≤ (D : ℝ) ^ 2 * (1 + 2 * M_pre4) := by
    dsimp only [b2]
    have hbk : ∀ j i k : Fin D, Integrable (fun Z : Fin D × Fin D → ℝ =>
        1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4 + A ^ 4 * |pairAmp hl h₀ P X w Z k j| ^ 4)
        (SoftClock.iid (Fin D × Fin D)) := fun j i k =>
      ((integrable_const 1).add ((hpa_m j i).1.const_mul (A ^ 4))).add ((hpa_m k j).1.const_mul (A ^ 4))
    have hbj : ∀ i j : Fin D, Integrable (fun Z : Fin D × Fin D → ℝ => ∑ k : Fin D,
        (1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4 + A ^ 4 * |pairAmp hl h₀ P X w Z k j| ^ 4))
        (SoftClock.iid (Fin D × Fin D)) := fun i j => integrable_finset_sum _ fun k _ => hbk j i k
    have hbi : ∀ i : Fin D, Integrable (fun Z : Fin D × Fin D → ℝ => gibbsPop p lam w i *
        ∑ j : Fin D, ∑ k : Fin D,
          (1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4 + A ^ 4 * |pairAmp hl h₀ P X w Z k j| ^ 4))
        (SoftClock.iid (Fin D × Fin D)) := fun i => (integrable_finset_sum _ fun j _ => hbj i j).const_mul _
    rw [integral_finset_sum _ fun i _ => hbi i]
    have hinner : ∀ i : Fin D, (∫ Z, ∑ j : Fin D, ∑ k : Fin D,
        (1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4 + A ^ 4 * |pairAmp hl h₀ P X w Z k j| ^ 4)
        ∂SoftClock.iid (Fin D × Fin D)) ≤ (D : ℝ) ^ 2 * (1 + 2 * M_pre4) := fun i => by
      rw [integral_finset_sum _ fun j _ => hbj i j]
      calc ∑ j : Fin D, ∫ Z, ∑ k : Fin D,
            (1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4 + A ^ 4 * |pairAmp hl h₀ P X w Z k j| ^ 4)
            ∂SoftClock.iid (Fin D × Fin D)
          ≤ ∑ _j : Fin D, ∑ _k : Fin D, (1 + 2 * M_pre4) := Finset.sum_le_sum fun j _ => by
              rw [integral_finset_sum _ fun k _ => hbk j i k]
              refine Finset.sum_le_sum fun k _ => ?_
              have h12 : Integrable (fun Z : Fin D × Fin D → ℝ =>
                  1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4) (SoftClock.iid (Fin D × Fin D)) :=
                (integrable_const 1).add ((hpa_m j i).1.const_mul (A ^ 4))
              rw [integral_add h12 ((hpa_m k j).1.const_mul (A ^ 4)),
                integral_add (integrable_const 1) ((hpa_m j i).1.const_mul (A ^ 4)),
                integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
              linarith only [mul_le_mul_of_nonneg_left (hpa_m j i).2 (pow_nonneg hA_nn 4),
                mul_le_mul_of_nonneg_left (hpa_m k j).2 (pow_nonneg hA_nn 4)]
        _ = (D : ℝ) ^ 2 * (1 + 2 * M_pre4) := by simp [nsmul_eq_mul, sq, mul_assoc]; ring
    calc ∑ i : Fin D, ∫ Z, gibbsPop p lam w i * _ ∂_
        ≤ ∑ i : Fin D, gibbsPop p lam w i * ((D : ℝ) ^ 2 * (1 + 2 * M_pre4)) := Finset.sum_le_sum fun i _ => by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hinner i) (gibbsPop_nonneg p lam hD w i)
      _ = (D : ℝ) ^ 2 * (1 + 2 * M_pre4) := by rw [← Finset.sum_mul, gibbsPop_sum_one p lam hD w, one_mul]
  let μZV := (SoftClock.iid (Fin D × Fin D)).prod (Joint.joint (FibreOf sl))
  have hm_ps : Measurable (fun z : (Fin D × Fin D → ℝ) × Joint.Frames (FibreOf sl) =>
      placedSingle hl h₀ p P X w sl Q z / (D : ℝ)) := by
    refine (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_).div_const _
    refine (measurable_const.mul ?_).mul ((Joint.intensity_cont i j).measurable.comp measurable_snd)
    simp_rw [← pairAmp_sq_eq_placedSquare]
    exact (hpa_meas i.1 j.1).pow_const 2 |>.comp measurable_fst
  have hm_pd : Measurable (fun z : (Fin D × Fin D → ℝ) × Joint.Frames (FibreOf sl) =>
      placedDouble hl h₀ p P X w sl Q z / (D : ℝ)) := by
    refine (Finset.measurable_sum _ fun v _ => Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun sw _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_).div_const _
    have hps_m : ∀ a b, Measurable (fun z : (Fin D × Fin D → ℝ) × Joint.Frames (FibreOf sl) =>
        placedSquare hl h₀ P X w a b z.1) := fun a b => by
      simp_rw [← pairAmp_sq_eq_placedSquare]; exact ((hpa_meas a b).pow_const 2).comp measurable_fst
    unfold Joint.filterWeight Joint.physical placedBare
    dsimp only
    exact ((measurable_const.mul ((hps_m i.1 j.1).mul (hps_m j.1 k.1))).mul measurable_const).mul
      (((Joint.intensity_cont i j).measurable.comp measurable_snd).mul
        ((Joint.intensity_cont j k).measurable.comp measurable_snd))
  have hps_pw : ∀ z : (Fin D × Fin D → ℝ) × Joint.Frames (FibreOf sl),
      |placedSingle hl h₀ p P X w sl Q z / (D : ℝ)| ≤ p.coupling ^ 2 * M₁ * b1 z.1 := fun ⟨Z, V⟩ => by
    rw [← instOneRate_pre_eq_placedSingle hl h₀ hP p hΦ hΩ hD sl X w hmono hch V Z Q hcore]
    have h1 := (bohr_simple_one_and_two_tag_rates (emitterEnergy p lam w) hinj
      (emitterCouplingPre hl h₀ P sl X w V Z Q) p.coupling p.Ω hΩ p.χ₁ p.χ₂ (gibbsPop p lam w)).1
    change instOneRate _ _ _ _ _ _ = _ at h1; dsimp only [gibbsDensity]; rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hd : 0 < emitterEnergy p lam w i - emitterEnergy p lam w j
    · have hji : j ≠ i := fun h => ne_of_gt (sub_pos.mp hd) (congrArg _ h.symm)
      rw [if_pos hd, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (gibbsPop_nonneg p lam hD w i),
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (emissionBath_nonneg hΩ), abs_of_nonneg (Complex.normSq_nonneg _)]
      have hg_nn := gibbsPop_nonneg p lam hD w i
      have hbt_nn := emissionBath_nonneg (ω := emitterEnergy p lam w i - emitterEnergy p lam w j) hΩ
      have hbt := emissionBath_le_one (ω := emitterEnergy p lam w i - emitterEnergy p lam w j) hΩ
      have hχ : |p.χ₁ (emitterEnergy p lam w i - emitterEnergy p lam w j)| ≤ M₁ := hb₁ _ _ (hch i) (hch j)
      have hns := hpre_sq_le V Z j i hji
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hbt (by positivity)) hχ (abs_nonneg _) (by positivity))
        hns (Complex.normSq_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [if_neg hd, abs_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hM₁)
        (mul_nonneg (gibbsPop_nonneg p lam hD w i) (by positivity))
  have hpd_pw : ∀ z : (Fin D × Fin D → ℝ) × Joint.Frames (FibreOf sl),
      |placedDouble hl h₀ p P X w sl Q z / (D : ℝ)| ≤ p.coupling ^ 4 * M₁ * M₂ * b2 z.1 := fun ⟨Z, V⟩ => by
    rw [← instTwoRate_pre_eq_placedDouble hl h₀ hP p hΦ hΩ hD sl X w hmono hch V Z Q hcore]
    have h2 := (bohr_simple_one_and_two_tag_rates (emitterEnergy p lam w) hinj
      (emitterCouplingPre hl h₀ P sl X w V Z Q) p.coupling p.Ω hΩ p.χ₁ p.χ₂ (gibbsPop p lam w)).2
    change instTwoRate _ _ _ _ _ _ _ = _ at h2; dsimp only [gibbsDensity]; rw [h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hd : 0 < emitterEnergy p lam w i - emitterEnergy p lam w j ∧
        0 < emitterEnergy p lam w j - emitterEnergy p lam w k
    · have hji : j ≠ i := fun h => ne_of_gt (sub_pos.mp hd.1) (congrArg _ h.symm)
      have hkj : k ≠ j := fun h => ne_of_gt (sub_pos.mp hd.2) (congrArg _ h.symm)
      rw [if_pos hd]
      simp only [abs_mul, abs_of_nonneg (gibbsPop_nonneg p lam hD w i),
        abs_of_nonneg (show 0 ≤ p.coupling ^ 4 by positivity),
        abs_of_nonneg (emissionBath_nonneg hΩ), abs_of_nonneg (Complex.normSq_nonneg _)]
      have hbt1 := emissionBath_le_one (ω := emitterEnergy p lam w i - emitterEnergy p lam w j) hΩ
      have hbt2 := emissionBath_le_one (ω := emitterEnergy p lam w j - emitterEnergy p lam w k) hΩ
      have hχ1 := hb₁ _ _ (hch i) (hch j)
      have hχ2 := hb₂ _ _ (hch j) (hch k)
      have hns : Complex.normSq (emitterCouplingPre hl h₀ P sl X w V Z Q j i) *
          Complex.normSq (emitterCouplingPre hl h₀ P sl X w V Z Q k j) ≤
          1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4 + A ^ 4 * |pairAmp hl h₀ P X w Z k j| ^ 4 := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have hu := hpre_4_le V Z j i hji
        have hv := hpre_4_le V Z k j hkj
        nlinarith only [sq_nonneg (‖emitterCouplingPre hl h₀ P sl X w V Z Q j i‖ ^ 2 -
          ‖emitterCouplingPre hl h₀ P sl X w V Z Q k j‖ ^ 2), hu, hv,
          pow_nonneg (norm_nonneg (emitterCouplingPre hl h₀ P sl X w V Z Q j i)) 4,
          pow_nonneg (norm_nonneg (emitterCouplingPre hl h₀ P sl X w V Z Q k j)) 4]
      calc gibbsPop p lam w i * p.coupling ^ 4 *
            emissionBath p.Ω (emitterEnergy p lam w i - emitterEnergy p lam w j) *
            |p.χ₁ (emitterEnergy p lam w i - emitterEnergy p lam w j)| *
            emissionBath p.Ω (emitterEnergy p lam w j - emitterEnergy p lam w k) *
            |p.χ₂ (emitterEnergy p lam w j - emitterEnergy p lam w k)| *
            Complex.normSq (emitterCouplingPre hl h₀ P sl X w V Z Q j i) *
            Complex.normSq (emitterCouplingPre hl h₀ P sl X w V Z Q k j)
          = gibbsPop p lam w i * p.coupling ^ 4 *
            emissionBath p.Ω (emitterEnergy p lam w i - emitterEnergy p lam w j) *
            |p.χ₁ (emitterEnergy p lam w i - emitterEnergy p lam w j)| *
            emissionBath p.Ω (emitterEnergy p lam w j - emitterEnergy p lam w k) *
            |p.χ₂ (emitterEnergy p lam w j - emitterEnergy p lam w k)| *
            (Complex.normSq (emitterCouplingPre hl h₀ P sl X w V Z Q j i) *
            Complex.normSq (emitterCouplingPre hl h₀ P sl X w V Z Q k j)) := by ring
        _ ≤ gibbsPop p lam w i * p.coupling ^ 4 * 1 * M₁ * 1 * M₂ *
            (1 + A ^ 4 * |pairAmp hl h₀ P X w Z j i| ^ 4 + A ^ 4 * |pairAmp hl h₀ P X w Z k j| ^ 4) := by
            have hg_nn := gibbsPop_nonneg p lam hD w i
            have hbt1_nn := emissionBath_nonneg (ω := emitterEnergy p lam w i - emitterEnergy p lam w j) hΩ
            have hbt2_nn := emissionBath_nonneg (ω := emitterEnergy p lam w j - emitterEnergy p lam w k) hΩ
            have hχ1' : |p.χ₁ (emitterEnergy p lam w i - emitterEnergy p lam w j)| ≤ M₁ := hb₁ _ _ (hch i) (hch j)
            have hχ2' : |p.χ₂ (emitterEnergy p lam w j - emitterEnergy p lam w k)| ≤ M₂ := hb₂ _ _ (hch j) (hch k)
            refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hbt1 (by positivity))
              hχ1' (abs_nonneg _) (by positivity)) hbt2 hbt2_nn (by positivity)) hχ2' (abs_nonneg _) (by positivity))
              hns (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by positivity)
        _ = _ := by ring
    · rw [if_neg hd, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (gibbsPop_nonneg p lam hD w i) (by positivity))
  have hps_i : Integrable (fun z => placedSingle hl h₀ p P X w sl Q z / (D : ℝ)) μZV :=
    (hb1_i.const_mul (p.coupling ^ 2 * M₁)).comp_fst _ |>.mono' hm_ps.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs, abs_div, abs_of_pos hDpos] using hps_pw z)
  have hpd_i : Integrable (fun z => placedDouble hl h₀ p P X w sl Q z / (D : ℝ)) μZV :=
    (hb2_i.const_mul (p.coupling ^ 4 * M₁ * M₂)).comp_fst _ |>.mono' hm_pd.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs, abs_div, abs_of_pos hDpos] using hpd_pw z)
  have hfst_zv : ∀ (f : (Fin D × Fin D → ℝ) → ℝ), Integrable f (SoftClock.iid (Fin D × Fin D)) →
      (∫ z, f z.1 ∂μZV) = ∫ Z, f Z ∂SoftClock.iid (Fin D × Fin D) := fun f hf => by
    rw [integral_prod _ (hf.comp_fst _)]; simp only [integral_const, probReal_univ, one_smul]
  have hrA_bd : |rateA hl h₀ p P X w sl Q| ≤ p.coupling ^ 2 * M₁ * (D : ℝ) * (1 + M_pre4) := by
    unfold rateA
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono hps_i.abs ((hb1_i.const_mul (p.coupling ^ 2 * M₁)).comp_fst _) hps_pw).trans ?_
    rw [hfst_zv _ (hb1_i.const_mul (p.coupling ^ 2 * M₁)), integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb1_int (mul_nonneg (sq_nonneg _) hM₁)).trans_eq (by ring)
  have hrQ_bd : |rateQ hl h₀ p P X w sl Q| ≤ p.coupling ^ 4 * M₁ * M₂ * (D : ℝ) ^ 2 * (1 + 2 * M_pre4) := by
    unfold rateQ
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono hpd_i.abs ((hb2_i.const_mul (p.coupling ^ 4 * M₁ * M₂)).comp_fst _) hpd_pw).trans ?_
    rw [hfst_zv _ (hb2_i.const_mul (p.coupling ^ 4 * M₁ * M₂)), integral_const_mul]
    have hc4 : 0 ≤ p.coupling ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
    exact (mul_le_mul_of_nonneg_left hb2_int
      (mul_nonneg (mul_nonneg hc4 hM₁) hM₂)).trans_eq (by ring)
  have hζ_ae : ∀ᵐ fld ∂fieldMeasure D, fld.2.2 ∈ Icc (1 : ℝ) 2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Icc))
  have hm_fld_O : ∀ V, Measurable (fun fld : FieldSpace D =>
      emitterCoupling hl h₀ P hD sl X w V fld Q) := fun V => by
    have hs : Measurable (fun fld : FieldSpace D => (V, fld)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_apply] using hm_O_Vf.comp hs
  have hdiff1_pw : ∀ V, ∀ᵐ fld ∂fieldMeasure D,
      |instOneRate (emitterEnergy p lam w) (emitterCoupling hl h₀ P hD sl X w V fld Q)
          p.coupling p.Ω p.χ₁ (gibbsDensity p lam hD w).matrix -
        placedSingle hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ)| ≤
      p.coupling ^ 2 * M₁ * (err * (2 + 2 * sc)) * b1 fld.1 := fun V => by
    refine hζ_ae.mono fun fld hζ => ?_
    have he_le : ‖((selectedBohrCouplingScale (canonicalHeatQ lam) *
        (Real.exp (-(D : ℝ)) / (D : ℝ) * fld.2.2) : ℝ) : ℂ)‖ ≤ err := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
        abs_of_pos (Real.exp_pos _), abs_of_pos hDpos, abs_of_nonneg (zero_le_one.trans hζ.1)]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hζ.2 (div_nonneg (Real.exp_pos _).le hDpos.le)) hsc_nn).trans_eq
        (by dsimp only [sc, err]; ring)
    rw [← instOneRate_pre_eq_placedSingle hl h₀ hP p hΦ hΩ hD sl X w hmono hch V fld.1 Q hcore]
    have h1 := (bohr_simple_one_and_two_tag_rates (emitterEnergy p lam w) hinj
      (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω hΩ p.χ₁ p.χ₂ (gibbsPop p lam w)).1
    have h10 := (bohr_simple_one_and_two_tag_rates (emitterEnergy p lam w) hinj
      (emitterCouplingPre hl h₀ P sl X w V fld.1 Q) p.coupling p.Ω hΩ p.χ₁ p.χ₂ (gibbsPop p lam w)).1
    change instOneRate _ _ _ _ _ _ = _ at h1 h10; dsimp only [gibbsDensity]; rw [h1, h10, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hd : 0 < emitterEnergy p lam w i - emitterEnergy p lam w j
    · have hji : j ≠ i := fun h => ne_of_gt (sub_pos.mp hd) (congrArg _ h.symm)
      rw [if_pos hd, if_pos hd, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (gibbsPop_nonneg p lam hD w i), abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (emissionBath_nonneg hΩ),
        emitterCoupling_offDiag_eq hl h₀ P hD sl X w V fld Q hji (hch j) (hch i)]
      have hg_nn := gibbsPop_nonneg p lam hD w i
      have hbt := emissionBath_le_one (ω := emitterEnergy p lam w i - emitterEnergy p lam w j) hΩ
      have hχ : |p.χ₁ (emitterEnergy p lam w i - emitterEnergy p lam w j)| ≤ M₁ := hb₁ _ _ (hch i) (hch j)
      have hfd := (one_factor_diff_le herr_nn he_le herr_le).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hpre_4_le V fld.1 j i hji)) (by positivity))
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hbt (by positivity)) hχ (abs_nonneg _) (by positivity))
        hfd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [if_neg hd, if_neg hd, _root_.sub_self, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (gibbsPop_nonneg p lam hD w i) (by positivity))
  have hdiff2_pw : ∀ V, ∀ᵐ fld ∂fieldMeasure D,
      |instTwoRate (emitterEnergy p lam w) (emitterCoupling hl h₀ P hD sl X w V fld Q)
          p.coupling p.Ω p.χ₁ p.χ₂ (gibbsDensity p lam hD w).matrix -
        placedDouble hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ)| ≤
      p.coupling ^ 4 * M₁ * M₂ * (err * (2 + 12 * sc + 16 * sc ^ 2 + 8 * sc ^ 3)) * b2 fld.1 := fun V => by
    refine hζ_ae.mono fun fld hζ => ?_
    have he_le : ‖((selectedBohrCouplingScale (canonicalHeatQ lam) *
        (Real.exp (-(D : ℝ)) / (D : ℝ) * fld.2.2) : ℝ) : ℂ)‖ ≤ err := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
        abs_of_pos (Real.exp_pos _), abs_of_pos hDpos, abs_of_nonneg (zero_le_one.trans hζ.1)]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hζ.2 (div_nonneg (Real.exp_pos _).le hDpos.le)) hsc_nn).trans_eq
        (by dsimp only [sc, err]; ring)
    rw [← instTwoRate_pre_eq_placedDouble hl h₀ hP p hΦ hΩ hD sl X w hmono hch V fld.1 Q hcore]
    have h2 := (bohr_simple_one_and_two_tag_rates (emitterEnergy p lam w) hinj
      (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω hΩ p.χ₁ p.χ₂ (gibbsPop p lam w)).2
    have h20 := (bohr_simple_one_and_two_tag_rates (emitterEnergy p lam w) hinj
      (emitterCouplingPre hl h₀ P sl X w V fld.1 Q) p.coupling p.Ω hΩ p.χ₁ p.χ₂ (gibbsPop p lam w)).2
    change instTwoRate _ _ _ _ _ _ _ = _ at h2 h20; dsimp only [gibbsDensity]; rw [h2, h20, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hd : 0 < emitterEnergy p lam w i - emitterEnergy p lam w j ∧
        0 < emitterEnergy p lam w j - emitterEnergy p lam w k
    · have hji : j ≠ i := fun h => ne_of_gt (sub_pos.mp hd.1) (congrArg _ h.symm)
      have hkj : k ≠ j := fun h => ne_of_gt (sub_pos.mp hd.2) (congrArg _ h.symm)
      rw [if_pos hd, if_pos hd]
      have hfac : gibbsPop p lam w i * p.coupling ^ 4 *
          emissionBath p.Ω (emitterEnergy p lam w i - emitterEnergy p lam w j) *
          p.χ₁ (emitterEnergy p lam w i - emitterEnergy p lam w j) *
          emissionBath p.Ω (emitterEnergy p lam w j - emitterEnergy p lam w k) *
          p.χ₂ (emitterEnergy p lam w j - emitterEnergy p lam w k) *
          Complex.normSq (emitterCoupling hl h₀ P hD sl X w V fld Q j i) *
          Complex.normSq (emitterCoupling hl h₀ P hD sl X w V fld Q k j) -
          gibbsPop p lam w i * p.coupling ^ 4 *
          emissionBath p.Ω (emitterEnergy p lam w i - emitterEnergy p lam w j) *
          p.χ₁ (emitterEnergy p lam w i - emitterEnergy p lam w j) *
          emissionBath p.Ω (emitterEnergy p lam w j - emitterEnergy p lam w k) *
          p.χ₂ (emitterEnergy p lam w j - emitterEnergy p lam w k) *
          Complex.normSq (emitterCouplingPre hl h₀ P sl X w V fld.1 Q j i) *
          Complex.normSq (emitterCouplingPre hl h₀ P sl X w V fld.1 Q k j) =
          (gibbsPop p lam w i * p.coupling ^ 4 *
          emissionBath p.Ω (emitterEnergy p lam w i - emitterEnergy p lam w j) *
          p.χ₁ (emitterEnergy p lam w i - emitterEnergy p lam w j) *
          emissionBath p.Ω (emitterEnergy p lam w j - emitterEnergy p lam w k) *
          p.χ₂ (emitterEnergy p lam w j - emitterEnergy p lam w k)) *
          (Complex.normSq (emitterCoupling hl h₀ P hD sl X w V fld Q j i) *
          Complex.normSq (emitterCoupling hl h₀ P hD sl X w V fld Q k j) -
          Complex.normSq (emitterCouplingPre hl h₀ P sl X w V fld.1 Q j i) *
          Complex.normSq (emitterCouplingPre hl h₀ P sl X w V fld.1 Q k j)) := by ring
      rw [hfac]
      simp only [abs_mul, abs_of_nonneg (gibbsPop_nonneg p lam hD w i),
        abs_of_nonneg (show 0 ≤ p.coupling ^ 4 by positivity),
        abs_of_nonneg (emissionBath_nonneg hΩ)]
      rw [emitterCoupling_offDiag_eq hl h₀ P hD sl X w V fld Q hji (hch j) (hch i),
        emitterCoupling_offDiag_eq hl h₀ P hD sl X w V fld Q hkj (hch k) (hch j)]
      have hg_nn := gibbsPop_nonneg p lam hD w i
      have hbt1 := emissionBath_le_one (ω := emitterEnergy p lam w i - emitterEnergy p lam w j) hΩ
      have hbt2 := emissionBath_le_one (ω := emitterEnergy p lam w j - emitterEnergy p lam w k) hΩ
      have hbt2_nn := emissionBath_nonneg (ω := emitterEnergy p lam w j - emitterEnergy p lam w k) hΩ
      have hχ1 : |p.χ₁ (emitterEnergy p lam w i - emitterEnergy p lam w j)| ≤ M₁ := hb₁ _ _ (hch i) (hch j)
      have hχ2 : |p.χ₂ (emitterEnergy p lam w j - emitterEnergy p lam w k)| ≤ M₂ := hb₂ _ _ (hch j) (hch k)
      have hfd := (two_factor_diff_le herr_nn he_le he_le herr_le).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl (hpre_4_le V fld.1 j i hji)) (hpre_4_le V fld.1 k j hkj)) (by positivity))
      exact (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hbt1 (by positivity))
        hχ1 (abs_nonneg _) (by positivity)) hbt2 hbt2_nn (by positivity)) hχ2 (abs_nonneg _) (by positivity))
        hfd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [if_neg hd, if_neg hd, _root_.sub_self, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (gibbsPop_nonneg p lam hD w i) (by positivity))
  have hps_Vi : ∀ V, Integrable (fun Z => placedSingle hl h₀ p P X w sl Q (Z, V) / (D : ℝ))
      (SoftClock.iid (Fin D × Fin D)) := fun V =>
    (hb1_i.const_mul (p.coupling ^ 2 * M₁)).mono'
      (hm_ps.comp (show Measurable (fun Z : Fin D × Fin D → ℝ => (Z, V)) from
        measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun Z => by simpa [Real.norm_eq_abs, abs_div, abs_of_pos hDpos] using hps_pw (Z, V))
  have hpd_Vi : ∀ V, Integrable (fun Z => placedDouble hl h₀ p P X w sl Q (Z, V) / (D : ℝ))
      (SoftClock.iid (Fin D × Fin D)) := fun V =>
    (hb2_i.const_mul (p.coupling ^ 4 * M₁ * M₂)).mono'
      (hm_pd.comp (show Measurable (fun Z : Fin D × Fin D → ℝ => (Z, V)) from
        measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun Z => by simpa [Real.norm_eq_abs, abs_div, abs_of_pos hDpos] using hpd_pw (Z, V))
  have hrA_eq : rateA hl h₀ p P X w sl Q =
      ∫ V, (∫ fld, placedSingle hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ) ∂fieldMeasure D)
        ∂Joint.joint (FibreOf sl) := by
    unfold rateA; rw [integral_prod_symm _ hps_i]
    refine integral_congr_ae (ae_of_all _ fun V => (integral_field_fst (hps_Vi V)).symm)
  have hrQ_eq : rateQ hl h₀ p P X w sl Q =
      ∫ V, (∫ fld, placedDouble hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ) ∂fieldMeasure D)
        ∂Joint.joint (FibreOf sl) := by
    unfold rateQ; rw [integral_prod_symm _ hpd_i]
    refine integral_congr_ae (ae_of_all _ fun V => (integral_field_fst (hpd_Vi V)).symm)
  refine ⟨hrA_bd, hrQ_bd, ?_, ?_⟩
  · -- One-tag connectivity integral bound
    have hV_diff : ∀ V, |(∫ fld, instOneRate (emitterEnergy p lam w)
        (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω p.χ₁
        (gibbsDensity p lam hD w).matrix ∂fieldMeasure D) -
      (∫ fld, placedSingle hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ) ∂fieldMeasure D)| ≤
      p.coupling ^ 2 * M₁ * K₁ * (1 + M_pre4) * Real.exp (-(D : ℝ)) := by
      intro V
      have hmi1 : Measurable (fun fld : FieldSpace D =>
          instOneRate (emitterEnergy p lam w) (emitterCoupling hl h₀ P hD sl X w V fld Q)
            p.coupling p.Ω p.χ₁ (gibbsDensity p lam hD w).matrix) :=
        trace_re_measurable_r.comp (bohr_tag_map_measurable _ _ _ _ _ measurable_const (hm_fld_O V) measurable_const hm₁)
      have hmp1 : Measurable (fun fld : FieldSpace D =>
          placedSingle hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ)) :=
        hm_ps.comp (show Measurable (fun fld : FieldSpace D => (fld.1, V)) from
          measurable_fst.prodMk measurable_const)
      have hpi1 : Integrable (fun fld : FieldSpace D =>
          placedSingle hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ)) (fieldMeasure D) :=
        ((hb1_i.const_mul (p.coupling ^ 2 * M₁)).comp_fst _).mono' hmp1.aestronglyMeasurable
          (ae_of_all _ fun fld => by simpa [Real.norm_eq_abs, abs_div, abs_of_pos hDpos] using hps_pw (fld.1, V))
      have hmaj1 : Integrable (fun fld : FieldSpace D =>
          p.coupling ^ 2 * M₁ * (err * (2 + 2 * sc)) * b1 fld.1) (fieldMeasure D) :=
        (hb1_i.const_mul _).comp_fst _
      have hdi1 : Integrable (fun fld : FieldSpace D =>
          instOneRate (emitterEnergy p lam w) (emitterCoupling hl h₀ P hD sl X w V fld Q)
            p.coupling p.Ω p.χ₁ (gibbsDensity p lam hD w).matrix -
          placedSingle hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ)) (fieldMeasure D) :=
        hmaj1.mono' (hmi1.sub hmp1).aestronglyMeasurable
          ((hdiff1_pw V).mono fun fld h => by simpa [Real.norm_eq_abs] using h)
      have hii1 : Integrable (fun fld : FieldSpace D =>
          instOneRate (emitterEnergy p lam w) (emitterCoupling hl h₀ P hD sl X w V fld Q)
            p.coupling p.Ω p.χ₁ (gibbsDensity p lam hD w).matrix) (fieldMeasure D) := by
        convert hdi1.add hpi1 using 1; ext x; exact (sub_add_cancel _ _).symm
      rw [← integral_sub hii1 hpi1]
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono_ae hdi1.abs hmaj1 (hdiff1_pw V)).trans ?_
      have hcf : (∫ fld : FieldSpace D, p.coupling ^ 2 * M₁ * (err * (2 + 2 * sc)) * b1 fld.1 ∂fieldMeasure D) =
          p.coupling ^ 2 * M₁ * (err * (2 + 2 * sc)) * ∫ Z, b1 Z ∂SoftClock.iid (Fin D × Fin D) := by
        rw [integral_const_mul, integral_field_fst hb1_i]
      rw [hcf]
      exact (mul_le_mul_of_nonneg_left hb1_int (by positivity)).trans_eq
        (by dsimp only [err, K₁]; field_simp [hDpos.ne'])
    have hV_pre_i : Integrable (fun V => ∫ fld, placedSingle hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ)
        ∂fieldMeasure D) (Joint.joint (FibreOf sl)) := by
      have heq : (fun V => ∫ fld, placedSingle hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ) ∂fieldMeasure D) =
          fun V => ∫ Z, placedSingle hl h₀ p P X w sl Q (Z, V) / (D : ℝ) ∂SoftClock.iid (Fin D × Fin D) :=
        funext fun V => integral_field_fst (hps_Vi V)
      rw [heq]; exact hps_i.integral_prod_right
    have hV_full_m : Measurable (fun V => ∫ fld, instOneRate (emitterEnergy p lam w)
        (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω p.χ₁
        (gibbsDensity p lam hD w).matrix ∂fieldMeasure D) :=
      ((trace_re_measurable_r.comp (bohr_tag_map_measurable _ _ _ _ _ measurable_const hm_O_Vf
        measurable_const hm₁)).stronglyMeasurable.integral_prod_right').measurable
    have hV_diff_i : Integrable (fun V => (∫ fld, instOneRate (emitterEnergy p lam w)
        (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω p.χ₁
        (gibbsDensity p lam hD w).matrix ∂fieldMeasure D) -
      (∫ fld, placedSingle hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ) ∂fieldMeasure D))
        (Joint.joint (FibreOf sl)) :=
      Integrable.of_bound (hV_full_m.aestronglyMeasurable.sub hV_pre_i.aestronglyMeasurable) _
        (ae_of_all _ fun V => by simpa [Real.norm_eq_abs] using hV_diff V)
    have hV_full_i : Integrable (fun V => ∫ fld, instOneRate (emitterEnergy p lam w)
        (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω p.χ₁
        (gibbsDensity p lam hD w).matrix ∂fieldMeasure D) (Joint.joint (FibreOf sl)) := by
      convert hV_diff_i.add hV_pre_i using 1; ext x; exact (sub_add_cancel _ _).symm
    rw [hrA_eq, ← integral_sub hV_full_i hV_pre_i, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun V =>
      (Real.norm_eq_abs _).trans_le (hV_diff V))).trans_eq (by rw [probReal_univ, mul_one])
  · -- Two-tag connectivity integral bound
    have hV_diff : ∀ V, |(∫ fld, instTwoRate (emitterEnergy p lam w)
        (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω p.χ₁ p.χ₂
        (gibbsDensity p lam hD w).matrix ∂fieldMeasure D) -
      (∫ fld, placedDouble hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ) ∂fieldMeasure D)| ≤
      p.coupling ^ 4 * M₁ * M₂ * K₂ * (1 + 2 * M_pre4) * (D : ℝ) * Real.exp (-(D : ℝ)) := by
      intro V
      have hmi2 : Measurable (fun fld : FieldSpace D =>
          instTwoRate (emitterEnergy p lam w) (emitterCoupling hl h₀ P hD sl X w V fld Q)
            p.coupling p.Ω p.χ₁ p.χ₂ (gibbsDensity p lam hD w).matrix) :=
        trace_re_measurable_r.comp (bohr_tag_map_measurable _ _ _ _ _ measurable_const (hm_fld_O V)
          (bohr_tag_map_measurable _ _ _ _ _ measurable_const (hm_fld_O V) measurable_const hm₁) hm₂)
      have hmp2 : Measurable (fun fld : FieldSpace D =>
          placedDouble hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ)) :=
        hm_pd.comp (show Measurable (fun fld : FieldSpace D => (fld.1, V)) from
          measurable_fst.prodMk measurable_const)
      have hpi2 : Integrable (fun fld : FieldSpace D =>
          placedDouble hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ)) (fieldMeasure D) :=
        ((hb2_i.const_mul (p.coupling ^ 4 * M₁ * M₂)).comp_fst _).mono' hmp2.aestronglyMeasurable
          (ae_of_all _ fun fld => by simpa [Real.norm_eq_abs, abs_div, abs_of_pos hDpos] using hpd_pw (fld.1, V))
      have hmaj2 : Integrable (fun fld : FieldSpace D =>
          p.coupling ^ 4 * M₁ * M₂ * (err * (2 + 12 * sc + 16 * sc ^ 2 + 8 * sc ^ 3)) * b2 fld.1) (fieldMeasure D) :=
        (hb2_i.const_mul _).comp_fst _
      have hdi2 : Integrable (fun fld : FieldSpace D =>
          instTwoRate (emitterEnergy p lam w) (emitterCoupling hl h₀ P hD sl X w V fld Q)
            p.coupling p.Ω p.χ₁ p.χ₂ (gibbsDensity p lam hD w).matrix -
          placedDouble hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ)) (fieldMeasure D) :=
        hmaj2.mono' (hmi2.sub hmp2).aestronglyMeasurable
          ((hdiff2_pw V).mono fun fld h => by simpa [Real.norm_eq_abs] using h)
      have hii2 : Integrable (fun fld : FieldSpace D =>
          instTwoRate (emitterEnergy p lam w) (emitterCoupling hl h₀ P hD sl X w V fld Q)
            p.coupling p.Ω p.χ₁ p.χ₂ (gibbsDensity p lam hD w).matrix) (fieldMeasure D) := by
        convert hdi2.add hpi2 using 1; ext x; exact (sub_add_cancel _ _).symm
      rw [← integral_sub hii2 hpi2]
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono_ae hdi2.abs hmaj2 (hdiff2_pw V)).trans ?_
      have hcf : (∫ fld : FieldSpace D,
          p.coupling ^ 4 * M₁ * M₂ * (err * (2 + 12 * sc + 16 * sc ^ 2 + 8 * sc ^ 3)) * b2 fld.1 ∂fieldMeasure D) =
          p.coupling ^ 4 * M₁ * M₂ * (err * (2 + 12 * sc + 16 * sc ^ 2 + 8 * sc ^ 3)) *
            ∫ Z, b2 Z ∂SoftClock.iid (Fin D × Fin D) := by
        rw [integral_const_mul, integral_field_fst hb2_i]
      rw [hcf]
      exact (mul_le_mul_of_nonneg_left hb2_int (by positivity)).trans_eq
        (by dsimp only [err, K₂]; field_simp [hDpos.ne'])
    have hV_pre_i : Integrable (fun V => ∫ fld, placedDouble hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ)
        ∂fieldMeasure D) (Joint.joint (FibreOf sl)) := by
      have heq : (fun V => ∫ fld, placedDouble hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ) ∂fieldMeasure D) =
          fun V => ∫ Z, placedDouble hl h₀ p P X w sl Q (Z, V) / (D : ℝ) ∂SoftClock.iid (Fin D × Fin D) :=
        funext fun V => integral_field_fst (hpd_Vi V)
      rw [heq]; exact hpd_i.integral_prod_right
    have hV_full_m : Measurable (fun V => ∫ fld, instTwoRate (emitterEnergy p lam w)
        (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω p.χ₁ p.χ₂
        (gibbsDensity p lam hD w).matrix ∂fieldMeasure D) :=
      ((trace_re_measurable_r.comp (bohr_tag_map_measurable _ _ _ _ _ measurable_const hm_O_Vf
        (bohr_tag_map_measurable _ _ _ _ _ measurable_const hm_O_Vf measurable_const hm₁) hm₂)).stronglyMeasurable.integral_prod_right').measurable
    have hV_diff_i : Integrable (fun V => (∫ fld, instTwoRate (emitterEnergy p lam w)
        (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω p.χ₁ p.χ₂
        (gibbsDensity p lam hD w).matrix ∂fieldMeasure D) -
      (∫ fld, placedDouble hl h₀ p P X w sl Q (fld.1, V) / (D : ℝ) ∂fieldMeasure D))
        (Joint.joint (FibreOf sl)) :=
      Integrable.of_bound (hV_full_m.aestronglyMeasurable.sub hV_pre_i.aestronglyMeasurable) _
        (ae_of_all _ fun V => by simpa [Real.norm_eq_abs] using hV_diff V)
    have hV_full_i : Integrable (fun V => ∫ fld, instTwoRate (emitterEnergy p lam w)
        (emitterCoupling hl h₀ P hD sl X w V fld Q) p.coupling p.Ω p.χ₁ p.χ₂
        (gibbsDensity p lam hD w).matrix ∂fieldMeasure D) (Joint.joint (FibreOf sl)) := by
      convert hV_diff_i.add hV_pre_i using 1; ext x; exact (sub_add_cancel _ _).symm
    rw [hrQ_eq, ← integral_sub hV_full_i hV_pre_i, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun V =>
      (Real.norm_eq_abs _).trans_le (hV_diff V))).trans_eq (by rw [probReal_univ, mul_one])

/-- Uniform exponential comparison between the actual physical infinitesimal tagged rates
`A_D, Q_D` on `emitterLaw` and the pre-connectivity ensemble rates `avgFirst, avgSecond`. -/
theorem emitter_rates_close_to_avg {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    (hP_symm : ∀ n x y, P n y x = P n x y)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (hm₁ : Measurable p.χ₁) (hm₂ : Measurable p.χ₂)
    {M₁ M₂ M_G M_ceil C_all : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hMG : 0 ≤ M_G) (hCa : 0 ≤ C_all)
    (hG : ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      0 ≤ nativeGKernel lam x y ∧ nativeGKernel lam x y ≤ M_G)
    (hb₁ : ∀ x y : ℝ, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |p.χ₁ (WallInverse.energy p lam x - WallInverse.energy p lam y)| ≤ M₁)
    (hb₂ : ∀ x y : ℝ, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |p.χ₂ (WallInverse.energy p lam x - WallInverse.energy p lam y)| ≤ M₂)
    {d J₀ J : ℕ} (hd : 1 ≤ d) {L_rate : ℝ} (hL : 0 ≤ L_rate) (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwSpec : Measurable wSpec)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    (hceil : ∀ ω, Joint.Core (asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ ω.2.2) (q0 ω)) ((2 ^ d : ℕ) : ℝ) M_ceil)
    (hspec : ∀ᵐ X ∂law lam (2 ^ d), StrictMono (wSpec X) ∧ ∀ k, |wSpec X k| ≤ chamber lam)
    (hwind : ∀ (X : Fin (2 ^ d) → ℝ), order lam X → ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |wind lam (sourceImage lam b₀) X x y| ≤ C_all)
    (hscale : ∀ w : Fin (2 ^ d) → ℝ, (∀ k, |w k| ≤ chamber lam) →
      ∀ i j, |pairAmpScale hl h₀ P w i j| ≤ 2) :
    let D := 2 ^ d
    let μE := emitterLaw hl h₀ P L_rate r wSpec hJ₀ hJ q0
    let μF := factoryMeasure lam D J₀ L_rate r
    let hD := Nat.two_pow_pos d
    let A_D := ∫ s, instOneRate (emitterEnergy p lam s.1) s.2 p.coupling p.Ω p.χ₁
      (gibbsDensity p lam hD s.1).matrix ∂μE
    let Q_D := ∫ s, instTwoRate (emitterEnergy p lam s.1) s.2 p.coupling p.Ω p.χ₁ p.χ₂
      (gibbsDensity p lam hD s.1).matrix ∂μE
    let A_avg := avgFirst hl h₀ p P μF wSpec factoryRaw (factorySlot hJ₀ hJ) q0
    let Q_avg := avgSecond hl h₀ p P μF wSpec factoryRaw (factorySlot hJ₀ hJ) q0
    |A_D - A_avg| + |Q_D - Q_avg| ≤
      emitterConnConst lam b₀ hl h₀ p M₁ M₂ M_G M_ceil C_all * (D : ℝ) * Real.exp (-(D : ℝ)) := by
  dsimp only
  let D := 2 ^ d
  have hD : 0 < D := Nat.two_pow_pos d
  have hD2 : 2 ≤ D := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  let μH : Measure (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) := Measure.pi fun _ => frameHaar
  haveI : IsProbabilityMeasure (law lam D) := WallInverse.probability hl hD2
  haveI : IsProbabilityMeasure μH := Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (fieldMeasure D) := fieldMeasure_isProbability D
  letI : MeasurableSpace (Fin J₀ × Fin J) := ⊤
  letI : MeasurableSingletonClass (Fin J₀ × Fin J) := ⟨fun _ => trivial⟩
  have hslot_m : Measurable (factorySlot (D := D) hJ₀ hJ) :=
    (measurable_of_countable (fun perm : Equiv.Perm (Fin D) => jointSlot D J₀ J hJ₀ hJ perm)).comp
      (measurable_snd.comp measurable_snd)
  have hm_rates := measurable_rates hl h₀ p P measurable_fst (hwSpec.comp measurable_fst) hq0 hP hm₁ hm₂ hslot_m
  let f1 : EmitterState D → ℝ := fun s =>
    instOneRate (emitterEnergy p lam s.1) s.2 p.coupling p.Ω p.χ₁ (gibbsDensity p lam hD s.1).matrix
  let f2 : EmitterState D → ℝ := fun s =>
    instTwoRate (emitterEnergy p lam s.1) s.2 p.coupling p.Ω p.χ₁ p.χ₂ (gibbsDensity p lam hD s.1).matrix
  have hE_m : Measurable (fun s : EmitterState D => emitterEnergy p lam s.1) :=
    (emitterEnergy_measurable p lam).comp measurable_fst
  have hρ_m : Measurable (fun s : EmitterState D => (gibbsDensity p lam hD s.1).matrix) :=
    (gibbsDensity_measurable p lam hD).comp measurable_fst
  have hf1_m : Measurable f1 :=
    trace_re_measurable_r.comp (bohr_tag_map_measurable _ _ _ _ _ hE_m measurable_snd hρ_m hm₁)
  have hf2_m : Measurable f2 :=
    trace_re_measurable_r.comp (bohr_tag_map_measurable _ _ _ _ _ hE_m measurable_snd
      (bohr_tag_map_measurable _ _ _ _ _ hE_m measurable_snd hρ_m hm₁) hm₂)
  set sc := |selectedBohrCouplingScale (canonicalHeatQ lam)|
  set A := sc * M_G * Real.sqrt M_ceil
  set C_pa4 := 8 * (2 * (1 + C_all)) ^ 4 + 384 * varianceBill hl b₀ ^ 2
  set M_pre4 := A ^ 4 * C_pa4
  set K₁ := 2 * sc * (2 + 2 * sc)
  set K₂ := 2 * sc * (2 + 12 * sc + 16 * sc ^ 2 + 8 * sc ^ 3)
  have htick_int : ∀ perm : Equiv.Perm (Fin D),
      Integrable (fun s => f1 (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s))
        (permSampleMeasure lam D J₀ J hJ₀ hJ perm) ∧
      Integrable (fun s => f2 (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s))
        (permSampleMeasure lam D J₀ J hJ₀ hJ perm) := fun perm => by
    haveI := permSampleMeasure_isProbability hl hD2 hJ₀ hJ perm
    haveI : IsProbabilityMeasure (Joint.joint (FibreOf (jointSlot D J₀ J hJ₀ hJ perm))) := by
      unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
    have hmp := permToEmitter_measurable hl h₀ P hP wSpec hwSpec hJ₀ hJ q0 hq0 perm
    have hO4_p := permSample_coupling_memLp_four hl h₀ P hP hd wSpec hwSpec hJ₀ hJ q0 hq0 hCa hceil
      (hspec.mono fun X hX => hX.2) hwind hscale perm
    have hch_p : ∀ᵐ s ∂permSampleMeasure lam D J₀ J hJ₀ hJ perm, ∀ k, |wSpec s.1.1.1 k| ≤ chamber lam :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (hspec.mono fun _ h => h.2)))
    have hgen := emitter_general_tag_tick_limits (permSampleMeasure lam D J₀ J hJ₀ hJ perm)
      (fun s => emitterEnergy p lam (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).1)
      (fun s => (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).2)
      (fun s => gibbsDensity p lam hD (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s).1)
      p.coupling hΩ (hE_m.comp hmp) (measurable_snd.comp hmp) (hρ_m.comp hmp) hO4_p
      p.χ₁ p.χ₂ hm₁ hm₂ hM₁ hM₂
      (hch_p.mono fun s hs a b _ => hb₁ _ _ (hs a) (hs b))
      (hch_p.mono fun s hs a b _ => hb₂ _ _ (hs a) (hs b))
    exact ⟨hgen.1, hgen.2.1⟩
  have hxu_good : ∀ᵐ xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) ∂(law lam D).prod μH,
      order lam xu.1 ∧ StrictMono (wSpec xu.1) ∧ ∀ k, |wSpec xu.1 k| ≤ chamber lam :=
    Measure.quasiMeasurePreserving_fst.ae ((WallInverse.inside lam D).and hspec)
  have hpt : ∀ perm : Equiv.Perm (Fin D),
      ∀ᵐ xu ∂(law lam D).prod μH,
        let sl := jointSlot D J₀ J hJ₀ hJ perm
        let Q := q0 (xu.1, xu.2, perm)
        |rateA hl h₀ p P xu.1 (wSpec xu.1) sl Q| ≤ p.coupling ^ 2 * M₁ * (D : ℝ) * (1 + M_pre4) ∧
        |rateQ hl h₀ p P xu.1 (wSpec xu.1) sl Q| ≤ p.coupling ^ 4 * M₁ * M₂ * (D : ℝ) ^ 2 * (1 + 2 * M_pre4) ∧
        |(∫ V, (∫ fld, f1 (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm ((xu, V), fld)) ∂fieldMeasure D)
            ∂Joint.joint (FibreOf sl)) - rateA hl h₀ p P xu.1 (wSpec xu.1) sl Q| ≤
          p.coupling ^ 2 * M₁ * K₁ * (1 + M_pre4) * Real.exp (-(D : ℝ)) ∧
        |(∫ V, (∫ fld, f2 (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm ((xu, V), fld)) ∂fieldMeasure D)
            ∂Joint.joint (FibreOf sl)) - rateQ hl h₀ p P xu.1 (wSpec xu.1) sl Q| ≤
          p.coupling ^ 4 * M₁ * M₂ * K₂ * (1 + 2 * M_pre4) * (D : ℝ) * Real.exp (-(D : ℝ)) := fun perm =>
    hxu_good.mono fun xu ⟨hord, hmono, hch⟩ => by
      have hslice : Measurable (fun p' : Joint.Frames (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)) × FieldSpace D =>
          ((xu, p'.1), p'.2) : Joint.Frames (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)) × FieldSpace D →
            PermSample (2 ^ d) J₀ J hJ₀ hJ perm) :=
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd
      have hm_O : Measurable (fun p' : Joint.Frames (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)) × FieldSpace D =>
          emitterCoupling hl h₀ P hD (jointSlot D J₀ J hJ₀ hJ perm) xu.1 (wSpec xu.1) p'.1 p'.2 (q0 (xu.1, xu.2, perm))) := by
        have hcomp := (measurable_snd.comp (permToEmitter_measurable hl h₀ P hP wSpec hwSpec hJ₀ hJ q0 hq0 perm)).comp hslice
        simpa only [Function.comp_apply, permToEmitter] using hcomp
      exact pre_integrals_eq_rateA_rateQ hl h₀ P hP_symm p hΦ hΩ hm₁ hm₂ hM₁.le hM₂.le hMG hCa hG hb₁ hb₂ hD
        (jointSlot D J₀ J hJ₀ hJ perm) xu.1 (wSpec xu.1) hmono hch (hwind xu.1 hord)
        (hscale (wSpec xu.1) hch) (q0 (xu.1, xu.2, perm)) (hceil (xu.1, xu.2, perm)) hm_O
  have hrA_sum := (integral_factoryMeasure_eq_sum hl hD2 hL r hm_rates.1 fun perm =>
    Integrable.of_bound ((hm_rates.1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).aestronglyMeasurable
      (p.coupling ^ 2 * M₁ * (D : ℝ) * (1 + M_pre4)) ((hpt perm).mono fun xu h => by simpa [Real.norm_eq_abs] using h.1)).2
  have hrQ_sum := (integral_factoryMeasure_eq_sum hl hD2 hL r hm_rates.2.1 fun perm =>
    Integrable.of_bound ((hm_rates.2.1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).aestronglyMeasurable
      (p.coupling ^ 4 * M₁ * M₂ * (D : ℝ) ^ 2 * (1 + 2 * M_pre4)) ((hpt perm).mono fun xu h => by simpa [Real.norm_eq_abs] using h.2.1)).2
  have hf1_sum := (integrable_and_integral_emitterLaw hl h₀ P hP hL r wSpec hwSpec hJ₀ hJ q0 hq0 hf1_m
    (fun perm => (htick_int perm).1)).2
  have hf2_sum := (integrable_and_integral_emitterLaw hl h₀ P hP hL r wSpec hwSpec hJ₀ hJ q0 hq0 hf2_m
    (fun perm => (htick_int perm).2)).2
  have hbound_sum : ∀ (b : ℝ) (F G : Equiv.Perm (Fin D) → ℝ),
      (∀ perm, |F perm - G perm| ≤ b) →
      |(∑ perm, interchangeProb L_rate r perm * F perm) - ∑ perm, interchangeProb L_rate r perm * G perm| ≤ b := by
    intro b F G hFG
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ perm, |interchangeProb L_rate r perm * F perm - interchangeProb L_rate r perm * G perm|
        ≤ ∑ perm, interchangeProb L_rate r perm * b := Finset.sum_le_sum fun perm _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (interchangeProb_nonneg hL r perm)]
            exact mul_le_mul_of_nonneg_left (hFG perm) (interchangeProb_nonneg hL r perm)
      _ = b := by rw [← Finset.sum_mul, interchangeProb_sum hL r, one_mul]
  have h1_eq : |∫ s, f1 s ∂emitterLaw hl h₀ P L_rate r wSpec hJ₀ hJ q0 -
      avgFirst hl h₀ p P (factoryMeasure lam D J₀ L_rate r) wSpec factoryRaw (factorySlot hJ₀ hJ) q0| ≤
      p.coupling ^ 2 * M₁ * K₁ * (1 + M_pre4) * Real.exp (-(D : ℝ)) := by
    dsimp only [Function.comp_apply] at hrA_sum
    dsimp only [avgFirst, factoryRaw]
    rw [hf1_sum, hrA_sum]
    refine hbound_sum (p.coupling ^ 2 * M₁ * K₁ * (1 + M_pre4) * Real.exp (-(D : ℝ)))
      (fun perm => ∫ s, f1 (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s) ∂permSampleMeasure lam D J₀ J hJ₀ hJ perm)
      (fun perm => ∫ xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ),
        rateA hl h₀ p P xu.1 (wSpec xu.1) (factorySlot hJ₀ hJ (xu.1, xu.2, perm)) (q0 (xu.1, xu.2, perm))
          ∂(law lam D).prod (Measure.pi fun _ => frameHaar))
      fun perm => ?_
    dsimp only
    haveI : IsProbabilityMeasure (Joint.joint (FibreOf (jointSlot D J₀ J hJ₀ hJ perm))) := by
      unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
    haveI := permSampleMeasure_isProbability hl hD2 hJ₀ hJ perm
    have hi := (htick_int perm).1
    unfold permSampleMeasure at hi ⊢
    rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left]
    have h1_i : Integrable (fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
        ∫ V, ∫ fld, f1 (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm ((xu, V), fld)) ∂fieldMeasure D
          ∂Joint.joint (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)))
        ((law lam D).prod (Measure.pi fun _ => frameHaar)) := hi.integral_prod_left.integral_prod_left
    have hr1_i : Integrable (fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
        rateA hl h₀ p P xu.1 (wSpec xu.1) (factorySlot hJ₀ hJ (xu.1, xu.2, perm)) (q0 (xu.1, xu.2, perm)))
        ((law lam D).prod (Measure.pi fun _ => frameHaar)) :=
      Integrable.of_bound (hm_rates.1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
        _ ((hpt perm).mono fun xu h => by simpa [Real.norm_eq_abs] using h.1)
    rw [← integral_sub h1_i hr1_i, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const ((hpt perm).mono fun xu h =>
      (Real.norm_eq_abs _).trans_le h.2.2.1)).trans_eq (by rw [probReal_univ, mul_one])
  have h2_eq : |∫ s, f2 s ∂emitterLaw hl h₀ P L_rate r wSpec hJ₀ hJ q0 -
      avgSecond hl h₀ p P (factoryMeasure lam D J₀ L_rate r) wSpec factoryRaw (factorySlot hJ₀ hJ) q0| ≤
      p.coupling ^ 4 * M₁ * M₂ * K₂ * (1 + 2 * M_pre4) * (D : ℝ) * Real.exp (-(D : ℝ)) := by
    dsimp only [Function.comp_apply] at hrQ_sum
    dsimp only [avgSecond, factoryRaw]
    rw [hf2_sum, hrQ_sum]
    refine hbound_sum (p.coupling ^ 4 * M₁ * M₂ * K₂ * (1 + 2 * M_pre4) * (D : ℝ) * Real.exp (-(D : ℝ)))
      (fun perm => ∫ s, f2 (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm s) ∂permSampleMeasure lam D J₀ J hJ₀ hJ perm)
      (fun perm => ∫ xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ),
        rateQ hl h₀ p P xu.1 (wSpec xu.1) (factorySlot hJ₀ hJ (xu.1, xu.2, perm)) (q0 (xu.1, xu.2, perm))
          ∂(law lam D).prod (Measure.pi fun _ => frameHaar))
      fun perm => ?_
    dsimp only
    haveI : IsProbabilityMeasure (Joint.joint (FibreOf (jointSlot D J₀ J hJ₀ hJ perm))) := by
      unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
    haveI := permSampleMeasure_isProbability hl hD2 hJ₀ hJ perm
    have hi := (htick_int perm).2
    unfold permSampleMeasure at hi ⊢
    rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left]
    have h2_i : Integrable (fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
        ∫ V, ∫ fld, f2 (permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm ((xu, V), fld)) ∂fieldMeasure D
          ∂Joint.joint (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)))
        ((law lam D).prod (Measure.pi fun _ => frameHaar)) := hi.integral_prod_left.integral_prod_left
    have hr2_i : Integrable (fun xu : (Fin D → ℝ) × (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) =>
        rateQ hl h₀ p P xu.1 (wSpec xu.1) (factorySlot hJ₀ hJ (xu.1, xu.2, perm)) (q0 (xu.1, xu.2, perm)))
        ((law lam D).prod (Measure.pi fun _ => frameHaar)) :=
      Integrable.of_bound (hm_rates.2.1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
        _ ((hpt perm).mono fun xu h => by simpa [Real.norm_eq_abs] using h.2.1)
    rw [← integral_sub h2_i hr2_i, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const ((hpt perm).mono fun xu h =>
      (Real.norm_eq_abs _).trans_le h.2.2.2)).trans_eq (by rw [probReal_univ, mul_one])
  have h1_le : p.coupling ^ 2 * M₁ * K₁ * (1 + M_pre4) * Real.exp (-(D : ℝ)) ≤
      p.coupling ^ 2 * M₁ * K₁ * (1 + M_pre4) * (D : ℝ) * Real.exp (-(D : ℝ)) := by
    have hnn : 0 ≤ p.coupling ^ 2 * M₁ * K₁ * (1 + M_pre4) * Real.exp (-(D : ℝ)) := by positivity
    nlinarith only [hnn, hD_ge1]
  unfold emitterConnConst
  change |∫ s, f1 s ∂_ - _| + |∫ s, f2 s ∂_ - _| ≤ _
  linarith only [h1_eq, h2_eq, h1_le]

end ConnectivityBounds

end SixBirdsBH.Replica.Gravitational.WallChart
