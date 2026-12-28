import SixBirdsBH.Replica.Gravitational.CanonicalFormedHaar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The canonical fixed-N packet columns are the vectorized disk-scaled
functions of the *same* local energy list. Its length is allowed to be random.
Only the spectral law and its moment estimate enter the Haar theorem. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame

open MeasureTheory Set Matrix SixBirdsQGGR
open CanonicalFormationBall CanonicalFormedHaar JtDysonAndEnsembleReturn
open scoped Matrix ComplexOrder ENNReal Matrix.Norms.L2Operator

variable {N : ℕ}

/-- Half a cell on either side of the centre, so for eight packets
the open support has radius 1/16. Neighbours meet only at a zero. -/
def scaled (j : Fin N) (E : ℝ) : ℝ := 2 * (N * (E-1) - (j.val + 1/2))
def bump (j : Fin N) (E : ℝ) := expNegInvGlue (1 - (scaled j E)^2)
def disk (E : ℝ) := Real.sinh (2 * Real.pi * Real.sqrt (2*E)) / (2 * Real.pi^2)
def normalizer (j : Fin N) := ∫ E, disk E * (bump j E)^2
def amplitude (j : Fin N) (E : ℝ) := bump j E / Real.sqrt (normalizer j)

private theorem smooth_bump (j : Fin N) : ContDiff ℝ (⊤ : ℕ∞) (bump j) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun E => 1 - scaled j E ^ 2) := by unfold scaled; fun_prop
  exact expNegInvGlue.contDiff.comp h

private theorem bump_window {j : Fin N} {E : ℝ} (h : bump j E ≠ 0) :
    -1 < scaled j E ∧ scaled j E < 1 := by
  have hh : 0 < 1 - (scaled j E)^2 :=
    lt_of_not_ge (h ∘ expNegInvGlue.zero_of_nonpos)
  constructor <;> nlinarith [sq_nonneg (scaled j E + 1), sq_nonneg (scaled j E - 1)]

theorem normalizer_positive (j : Fin N) : 0 < normalizer j := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : (j.val:ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have hc : Continuous (fun E => disk E * (bump j E)^2) := by
    exact (by unfold disk; fun_prop : Continuous disk).mul ((smooth_bump j).continuous.pow 2)
  have hcpt : HasCompactSupport (fun E => disk E * (bump j E)^2) := by
    apply HasCompactSupport.intro (K:=Icc 1 2) isCompact_Icc
    intro E hE
    suffices h : bump j E = 0 by simp [h]
    by_contra hb
    have ⟨hl,hu⟩ := bump_window hb
    unfold scaled at hl hu
    apply hE
    constructor
    · by_contra! h
      nlinarith [mul_neg_of_pos_of_neg hn (sub_neg.mpr h), Nat.cast_nonneg j.val (α:=ℝ)]
    · by_contra! h
      nlinarith [mul_pos hn (sub_pos.mpr h)]
  let c : ℝ := 1 + (j.val + 1/2) / N
  have hsc : scaled j c = 0 := by unfold scaled c; field_simp; ring
  have hb : 0 < bump j c := expNegInvGlue.pos_of_pos (by rw [hsc]; norm_num)
  have hcp : 0 < c := by dsimp [c]; positivity
  have hd : 0 < disk c := div_pos (Real.sinh_pos_iff.mpr (by positivity)) (by positivity)
  exact integral_pos_of_integrable_nonneg_nonzero hc (hc.integrable_of_hasCompactSupport hcpt)
    (fun E => mul_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (by positivity))
      (sq_nonneg _)) (mul_pos hd (sq_pos_of_pos hb)).ne'

theorem band_integral (j : Fin N) : (∫ E, disk E * (amplitude j E)^2) = 1 := by
  simp_rw [amplitude, div_pow, Real.sq_sqrt (normalizer_positive j).le, mul_div_assoc']
  rw [integral_div]
  exact div_self (normalizer_positive j).ne'

private theorem disjoint_packets (i j : Fin N) (hij : i ≠ j) (E : ℝ) :
    amplitude i E * amplitude j E = 0 := by
  suffices (bump i E = 0 ∨ bump j E = 0) by rcases this with h|h <;> simp [amplitude,h]
  by_contra! h
  have ⟨hi,hi'⟩ := bump_window h.1
  have ⟨hj,hj'⟩ := bump_window h.2
  unfold scaled at *
  rcases lt_or_gt_of_ne hij with h|h
  · have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    linarith
  · have hh : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    linarith

abbrev Spectrum := Σ n : ℕ, Fin n → ℝ

def weights (κ : ℝ) (s : Spectrum) (j : Fin N) :=
  κ⁻¹ * ∑ a, (amplitude j (s.2 a))^2

theorem weights_measurable (κ : ℝ) (j : Fin N) : Measurable (fun s => weights κ s j) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  suffices hh : Measurable (fun E : Fin n → ℝ => κ⁻¹ * ∑ a, (amplitude j (E a))^2) from hh hS
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro a _
  exact (((smooth_bump j).continuous.div_const _).measurable.comp (measurable_pi_apply a)).pow_const 2

def physicalFrame (κ : ℝ) (s : Spectrum) :
    CMatrix (Fin s.1 × Fin s.1) (Fin N) := fun ab j =>
  if ab.1 = ab.2 then (amplitude j (s.2 ab.1) / Real.sqrt κ : ℝ) else 0

theorem physical_gram {κ : ℝ} (hκ : 0 < κ) (s : Spectrum) :
    (physicalFrame (N:=N) κ s)ᴴ * physicalFrame κ s = diagonal (fun j => (weights κ s j : ℂ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalFrame, Fintype.sum_prod_type]
  simp only [apply_ite, star_zero, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases hij : i = j
  · subst j
    simp [weights, Finset.mul_sum, ← sq, div_eq_inv_mul, ← Complex.ofReal_pow,
      mul_pow, inv_pow, Real.sq_sqrt hκ.le, Complex.ofReal_sum]
  · simp [hij,div_mul_div_comm, ← Complex.ofReal_mul, disjoint_packets i j hij]

/-- Every fixed realization has the same current unitary as its diagonal
Gram representative, even when the number of energies varies between draws. -/
theorem gram_determines_exposure {M P : Type*} [Fintype M] [Fintype P]
    [DecidableEq M] [DecidableEq P] (F : CMatrix M (Fin N)) (G : CMatrix P (Fin N))
    (h : Fᴴ * F = Gᴴ * G) (B : CMatrix (Fin N) (Fin N)) :
    canonicalFullGramUnitary F B = canonicalFullGramUnitary G B := by
  have hb : (F * B)ᴴ * F = (G * B)ᴴ * G := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, h]
  have ha : (F * B)ᴴ * (F * B) = (G * B)ᴴ * (G * B) := by
    rw [← Matrix.mul_assoc, hb, Matrix.mul_assoc]
  simp only [canonicalFullGramUnitary,ha,hb,h]

local instance matrixMeas (P Q : Type*) : MeasurableSpace (CMatrix P Q) := borel _
local instance matrixBorel (P Q : Type*) : BorelSpace (CMatrix P Q) := ⟨rfl⟩

def squareFrame (r : Fin N → ℝ) : CMatrix (Fin N) (Fin N) :=
  diagonal (fun i => (Real.sqrt (r i) : ℂ))

private theorem squareContinuous : Continuous (squareFrame (N:=N)) := by
  apply continuous_matrix
  intro i j
  by_cases h : i = j
  · subst j
    simpa [squareFrame] using Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_apply i))
  · simpa [squareFrame,Matrix.diagonal_apply,h] using (continuous_const (y:=(0:ℂ)) (X:=Fin N → ℝ))

private theorem square_gram (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (squareFrame r)ᴴ * squareFrame r = diagonal (fun i => (r i : ℂ)) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [squareFrame, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hr i)]
  · simp [squareFrame,h]

private theorem weights_nonneg {κ : ℝ} (hκ : 0 < κ) (s : Spectrum) (j : Fin N) : 0 ≤ weights κ s j :=
  mul_nonneg (inv_nonneg.mpr hκ.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The rotation proof remains on the original U₀ even when the number of
energies, hence the number of rows of the physical frame, is random. -/
theorem physical_exposure {κ : ℝ} (hκ : 0 < κ) (s : Spectrum) (B : CMatrix (Fin N) (Fin N)) :
    canonicalFullGramUnitary (physicalFrame κ s) B =
      canonicalFullGramUnitary (squareFrame (weights κ s)) B :=
  gram_determines_exposure _ _ ((physical_gram hκ s).trans
    (square_gram _ (weights_nonneg hκ s)).symm) B

/-- All frame and measurability assumptions for the canonical operational
source on a locally finite spectrum, at fixed N. The source moment on
the actual spectral law is explicit. -/
theorem packet_box_Haar {κ m g T : ℝ} (hκ : 0 < κ) (hN : 2 ≤ N)
    (μ : Measure Spectrum) [IsProbabilityMeasure μ]
    (hg : 0 < g) (hT : 2*g*(N+2) < T)
    (hi : Integrable (fun w => ∑ i : Fin N, (weights κ w i - 1)^8) μ)
    (h8 : ∫ w, (∑ i : Fin N, (weights κ w i - 1)^8) ∂μ ≤ m * κ^(-8 : ℤ))
    (hκ₈ : 1024*m ≤ κ^(8 : ℕ)) :
    let r := weights (N:=N) κ
    let H := spectralBoxEvent r
    let F (w : Spectrum) := squareFrame (r w)
    let hF (w : H) : ((F w)ᴴ * F w).PosDef :=
      square_gram _ (weights_nonneg hκ w) ▸ Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr
        (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (w.property i).1))
    let source := (μ.comap ((↑) : H → Spectrum)).prod
      (vecGaussian (Fin N × (Fin N ⊕ Fin 2)))
    let E : Set (H × Sample (Fin N) (Fin 2)) := {p | p.2 ∈ formation (r p.1) g T}
    let U := fun p : H × Sample (Fin N) (Fin 2) => exposure (F p.1) (hF p.1) p.2
    0 < source E ∧ (source E) ≠ ⊤ ∧
      (((source E)⁻¹ • source.restrict E).map U = SixBirdsBH.Replica.Scrambling.frameHaar) := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  apply operational_box_Haar μ (weights κ) (fun w => squareFrame (weights κ w))
    (squareContinuous.measurable.comp (measurable_pi_lambda _ (weights_measurable κ)))
    (weights_measurable κ) (fun w => square_gram _ (weights_nonneg hκ w))
    (Fin.castLEEmb hN) hκ hg _ hi h8 hκ₈
  simpa using hT

#print axioms physical_exposure
#print axioms packet_box_Haar
#print axioms normalizer_positive
#print axioms band_integral
#print axioms physical_gram
#print axioms weights_measurable
#print axioms gram_determines_exposure
end SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
