import SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame

/-!
# Literal `1/(4N)` Operational Packet Frame, Normalization, and Physical Gram Exposure

Defines the operational packet family on `[1, 2]` with centers `c_j = 1 + (j + 1/2)/N` and
half-width `d = 1/(4N)` (kept strictly distinct from the `1/(2N)` canonical family in
`CanonicalPacketFrame`), proves `C^{24}` smoothness, strict interior support in `(1, 2)`,
strict disjointness, positive disk normalization (`∫_1^2 opWeight j E * disk E = 1`),
physical vectorized frame Gram equality `Fᴴ * F = diag(opWeights κ s)`, and pointwise
exposure equality with `squareFrame (opWeights κ s)` via `gram_determines_exposure`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketOperational

open MeasureTheory Set Matrix SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalFormationBall
open SixBirdsBH.Replica.Gravitational.CanonicalFormedHaar
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open scoped Matrix ComplexOrder ENNReal Matrix.Norms.L2Operator

variable {N : ℕ}

/-- Operational packet center `c_j = 1 + (j + 1/2) / N`. -/
def opCenter (j : Fin N) : ℝ :=
  1 + ((j.val : ℝ) + 1 / 2) / (N : ℝ)

/-- Operational packet half-width `d = 1 / (4N)` (distinct from the canonical `1/(2N)` radius). -/
def opRadius (N : ℕ) : ℝ :=
  1 / (4 * (N : ℝ))

/-- Rescaled operational packet coordinate `(E - c_j) / d = 4 (N (E - 1) - (j + 1/2))`. -/
def opScaled (j : Fin N) (E : ℝ) : ℝ :=
  4 * ((N : ℝ) * (E - 1) - ((j.val : ℝ) + 1 / 2))

/-- Unnormalized smooth operational bump `exp(-1/(1 - ((E - c_j)/d)^2))` on `|E - c_j| < d`. -/
def opBump (j : Fin N) (E : ℝ) : ℝ :=
  expNegInvGlue (1 - (opScaled j E) ^ 2)

/-- Operational disk-measure normalization constant `∫ E, disk E * (opBump j E)^2`. -/
def opNormalizer (j : Fin N) : ℝ :=
  ∫ E, disk E * (opBump j E) ^ 2

/-- Disk-normalized operational packet amplitude `f_j(E) = opBump j E / √(opNormalizer j)`. -/
def opAmplitude (j : Fin N) (E : ℝ) : ℝ :=
  opBump j E / Real.sqrt (opNormalizer j)

/-- Squared operational packet weight `w_j^{op}(E) = (opAmplitude j E)^2`. -/
def opWeight (j : Fin N) (E : ℝ) : ℝ :=
  (opAmplitude j E) ^ 2

/-- Normalized operational packet diagonal weights `r_j^{op}(κ, s) = κ⁻¹ ∑_a w_j^{op}(E_a)`. -/
def opWeights (κ : ℝ) (s : Spectrum) (j : Fin N) : ℝ :=
  κ⁻¹ * ∑ a, opWeight j (s.2 a)

/-- Literal physical vectorized operational frame `F e_j = κ^{-1/2} vec(f_j(H_U))`
on the variable-dimension diagonal spectral carrier `Fin s.1 × Fin s.1`. -/
def opPhysicalFrame (κ : ℝ) (s : Spectrum) :
    CMatrix (Fin s.1 × Fin s.1) (Fin N) := fun ab j =>
  if ab.1 = ab.2 then (opAmplitude j (s.2 ab.1) / Real.sqrt κ : ℝ) else 0

/-- Reindexed literal physical vectorized operational frame on an equivalent basis `I`. -/
def opPhysicalFrameOn {I : Type*} (e : Fin N ≃ I) (κ : ℝ) (s : Spectrum) :
    CMatrix (Fin s.1 × Fin s.1) I := fun ab i =>
  opPhysicalFrame κ s ab (e.symm i)

/-- Reindexed fixed-dimensional diagonal square frame `diag(√(r_{e⁻¹ i}))` on `I`. -/
def opSquareFrameOn {I : Type*} [DecidableEq I] (e : Fin N ≃ I) (r : Fin N → ℝ) :
    CMatrix I I :=
  diagonal (fun i => (Real.sqrt (r (e.symm i)) : ℂ))

theorem opScaled_eq_div (j : Fin N) (E : ℝ) :
    opScaled j E = (E - opCenter j) / opRadius N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := j.isLt; omega)).ne'
  unfold opScaled opCenter opRadius
  field_simp [hN]
  ring

theorem opBump_smooth (j : Fin N) : ContDiff ℝ (⊤ : ℕ∞) (opBump j) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun E : ℝ => 1 - (opScaled j E) ^ 2) := by
    unfold opScaled; fun_prop
  exact expNegInvGlue.contDiff.comp h

theorem opWeight_contDiff24 (j : Fin N) : ContDiff ℝ 24 (opWeight j) := by
  unfold opWeight opAmplitude opBump
  have h : ContDiff ℝ 24 (fun E : ℝ => 1 - (opScaled j E) ^ 2) := by unfold opScaled; fun_prop
  exact (((expNegInvGlue.contDiff (n := 24)).comp h).div_const _).pow 2

theorem opWeight_nonneg (j : Fin N) (E : ℝ) : 0 ≤ opWeight j E :=
  sq_nonneg _

theorem opBump_window {j : Fin N} {E : ℝ} (h : opBump j E ≠ 0) :
    -1 < opScaled j E ∧ opScaled j E < 1 := by
  have hh : 0 < 1 - (opScaled j E) ^ 2 :=
    lt_of_not_ge (h ∘ expNegInvGlue.zero_of_nonpos)
  constructor <;> nlinarith [sq_nonneg (opScaled j E + 1), sq_nonneg (opScaled j E - 1)]

theorem opBump_abs_lt_radius {j : Fin N} {E : ℝ} (h : opBump j E ≠ 0) :
    |E - opCenter j| < opRadius N := by
  have ⟨hl, hu⟩ := opBump_window h
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hrad : 0 < opRadius N := by unfold opRadius; positivity
  rw [opScaled_eq_div] at hl hu
  rw [abs_lt]
  exact ⟨by rwa [lt_div_iff₀ hrad, neg_one_mul] at hl, by rwa [div_lt_iff₀ hrad, one_mul] at hu⟩

theorem opBump_supp_interior {j : Fin N} {E : ℝ} (h : opBump j E ≠ 0) :
    E ∈ Ioo (1 : ℝ) 2 := by
  have ⟨hl, hu⟩ := opBump_window h
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hj1 : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
  unfold opScaled at hl hu
  constructor
  · by_contra! hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hN.le (sub_nonpos.mpr hle)]
  · by_contra! hge
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ E - 1 by linarith) hN.le]

theorem opWeight_supp_interior {j : Fin N} {E : ℝ} (h : opWeight j E ≠ 0) :
    E ∈ Ioo (1 : ℝ) 2 :=
  opBump_supp_interior (j := j) fun hb => h (by simp [opWeight, opAmplitude, hb])

theorem opWeight_supp (j : Fin N) : ∀ E ∉ Icc (1 : ℝ) 2, opWeight j E = 0 := fun E hE => by
  by_contra hne
  have hmem := opWeight_supp_interior hne
  exact hE ⟨hmem.1.le, hmem.2.le⟩

theorem opNormalizer_pos (j : Fin N) : 0 < opNormalizer j := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hc : Continuous (fun E => disk E * (opBump j E) ^ 2) :=
    (by unfold disk; fun_prop : Continuous disk).mul ((opBump_smooth j).continuous.pow 2)
  have hcpt : HasCompactSupport (fun E => disk E * (opBump j E) ^ 2) :=
    HasCompactSupport.intro (K := Icc 1 2) isCompact_Icc fun E hE => by
      suffices h : opBump j E = 0 by simp [h]
      by_contra hb
      have hmem := opBump_supp_interior hb
      exact hE ⟨hmem.1.le, hmem.2.le⟩
  have hsc : opScaled j (opCenter j) = 0 := by rw [opScaled_eq_div, sub_self, zero_div]
  have hb : 0 < opBump j (opCenter j) := expNegInvGlue.pos_of_pos (by rw [hsc]; norm_num)
  have hcp : 0 < opCenter j := by unfold opCenter; positivity
  have hd : 0 < disk (opCenter j) := div_pos (Real.sinh_pos_iff.mpr (by positivity)) (by positivity)
  exact integral_pos_of_integrable_nonneg_nonzero hc (hc.integrable_of_hasCompactSupport hcpt)
    (fun E => mul_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (by positivity))
      (sq_nonneg _)) (mul_pos hd (sq_pos_of_pos hb)).ne'

theorem opWeight_integral_univ (j : Fin N) : (∫ E, disk E * opWeight j E) = 1 := by
  simp_rw [opWeight, opAmplitude, div_pow, Real.sq_sqrt (opNormalizer_pos j).le, mul_div_assoc']
  rw [integral_div]
  exact div_self (opNormalizer_pos j).ne'

theorem opWeight_disk_integral (j : Fin N) :
    (∫ E in (1 : ℝ)..2, opWeight j E * disk E) = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun E hE => by rw [opWeight_supp j E hE, zero_mul]]
  simpa only [mul_comm] using opWeight_integral_univ j

theorem opAmplitude_disjoint (i j : Fin N) (hij : i ≠ j) (E : ℝ) :
    opAmplitude i E * opAmplitude j E = 0 := by
  suffices h : opBump i E = 0 ∨ opBump j E = 0 by
    rcases h with h | h <;> simp [opAmplitude, h]
  by_contra! h
  have ⟨hi, hi'⟩ := opBump_window h.1
  have ⟨hj, hj'⟩ := opBump_window h.2
  unfold opScaled at *
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
    linarith
  · have hh : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
    linarith

theorem opWeights_nonneg {κ : ℝ} (hκ : 0 < κ) (s : Spectrum) (j : Fin N) :
    0 ≤ opWeights κ s j :=
  mul_nonneg (inv_nonneg.mpr hκ.le) (Finset.sum_nonneg fun _ _ => opWeight_nonneg j _)

theorem opWeights_measurable (κ : ℝ) (j : Fin N) :
    Measurable (fun s : Spectrum => opWeights (N := N) κ s j) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  suffices hh : Measurable (fun E : Fin n → ℝ => κ⁻¹ * ∑ a, opWeight j (E a)) from hh hS
  refine measurable_const.mul (Finset.measurable_sum _ fun a _ => ?_)
  exact ((opWeight_contDiff24 j).continuous.measurable).comp (measurable_pi_apply a)

theorem opPhysicalFrame_gram {κ : ℝ} (hκ : 0 < κ) (s : Spectrum) :
    (opPhysicalFrame (N := N) κ s)ᴴ * opPhysicalFrame κ s =
      diagonal (fun j => (opWeights κ s j : ℂ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, opPhysicalFrame, Fintype.sum_prod_type]
  simp only [apply_ite, star_zero, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases hij : i = j
  · subst j
    simp [opWeights, opWeight, Finset.mul_sum, ← sq, div_eq_inv_mul, ← Complex.ofReal_pow,
      mul_pow, inv_pow, Real.sq_sqrt hκ.le, Complex.ofReal_sum]
  · simp [hij, div_mul_div_comm, ← Complex.ofReal_mul, opAmplitude_disjoint i j hij]

theorem opSquareFrame_gram (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (squareFrame r)ᴴ * squareFrame r = diagonal (fun i => (r i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [squareFrame, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hr i)]
  · simp [squareFrame, h]

theorem opPhysicalFrame_exposure_eq_squareFrame {κ : ℝ} (hκ : 0 < κ) (s : Spectrum)
    (B : CMatrix (Fin N) (Fin N)) :
    canonicalFullGramUnitary (opPhysicalFrame (N := N) κ s) B =
      canonicalFullGramUnitary (squareFrame (opWeights κ s)) B :=
  gram_determines_exposure _ _
    ((opPhysicalFrame_gram hκ s).trans (opSquareFrame_gram _ (opWeights_nonneg hκ s)).symm) B

/-- General-index Gram-determines-exposure lemma (for reindexed `Basis W₄` carriers). -/
theorem gram_determines_exposure_on {I M P : Type*} [Fintype I] [DecidableEq I]
    [Fintype M] [Fintype P] [DecidableEq M] [DecidableEq P]
    (F : CMatrix M I) (G : CMatrix P I)
    (h : Fᴴ * F = Gᴴ * G) (B : CMatrix I I) :
    canonicalFullGramUnitary F B = canonicalFullGramUnitary G B := by
  have hb : (F * B)ᴴ * F = (G * B)ᴴ * G := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, h]
  have ha : (F * B)ᴴ * (F * B) = (G * B)ᴴ * (G * B) := by
    rw [← Matrix.mul_assoc, hb, Matrix.mul_assoc]
  simp only [canonicalFullGramUnitary, ha, hb, h]

theorem opPhysicalFrameOn_gram {I : Type*} [Fintype I] [DecidableEq I] (e : Fin N ≃ I)
    {κ : ℝ} (hκ : 0 < κ) (s : Spectrum) :
    (opPhysicalFrameOn e κ s)ᴴ * opPhysicalFrameOn e κ s =
      diagonal (fun i => (opWeights κ s (e.symm i) : ℂ)) := by
  ext i j
  have h := congrFun (congrFun (opPhysicalFrame_gram (N := N) hκ s) (e.symm i)) (e.symm j)
  simpa [opPhysicalFrameOn, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, e.symm.injective.eq_iff] using h

theorem opSquareFrameOn_gram {I : Type*} [Fintype I] [DecidableEq I] (e : Fin N ≃ I)
    (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (opSquareFrameOn e r)ᴴ * opSquareFrameOn e r =
      diagonal (fun i => (r (e.symm i) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [opSquareFrameOn, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hr (e.symm i))]
  · simp [opSquareFrameOn, h]

theorem opPhysicalFrameOn_exposure_eq_squareFrameOn {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin N ≃ I) {κ : ℝ} (hκ : 0 < κ) (s : Spectrum) (B : CMatrix I I) :
    canonicalFullGramUnitary (opPhysicalFrameOn e κ s) B =
      canonicalFullGramUnitary (opSquareFrameOn e (opWeights κ s)) B :=
  gram_determines_exposure_on _ _
    ((opPhysicalFrameOn_gram e hκ s).trans (opSquareFrameOn_gram e _ (opWeights_nonneg hκ s)).symm) B

local instance opMatrixMeas (P Q : Type*) : MeasurableSpace (CMatrix P Q) := borel _
local instance opMatrixBorel (P Q : Type*) : BorelSpace (CMatrix P Q) := ⟨rfl⟩

theorem opSquareFrame_continuous : Continuous (squareFrame (N := N)) := by
  apply continuous_matrix
  intro i j
  by_cases h : i = j
  · subst j
    simpa [squareFrame] using Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_apply i))
  · simpa [squareFrame, Matrix.diagonal_apply, h] using (continuous_const (y := (0 : ℂ)) (X := Fin N → ℝ))

theorem opSquareFrame_measurable (κ : ℝ) :
    Measurable (fun s : Spectrum => squareFrame (opWeights (N := N) κ s)) :=
  opSquareFrame_continuous.measurable.comp (measurable_pi_lambda _ (opWeights_measurable κ))

theorem opSquareFrameOn_continuous {I : Type*} [Fintype I] [DecidableEq I] (e : Fin N ≃ I) :
    Continuous (opSquareFrameOn e) := by
  apply continuous_matrix
  intro i j
  by_cases h : i = j
  · subst j
    simpa [opSquareFrameOn] using Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_apply (e.symm i)))
  · simpa [opSquareFrameOn, Matrix.diagonal_apply, h] using
      (continuous_const (y := (0 : ℂ)) (X := Fin N → ℝ))

theorem opSquareFrameOn_measurable {I : Type*} [Fintype I] [DecidableEq I] (e : Fin N ≃ I) (κ : ℝ) :
    Measurable (fun s : Spectrum => opSquareFrameOn e (opWeights (N := N) κ s)) :=
  (opSquareFrameOn_continuous e).measurable.comp (measurable_pi_lambda _ (opWeights_measurable κ))

end SixBirdsBH.Replica.Gravitational.PacketOperational
