import SixBirdsBH.Replica.Gravitational.BohrRetainedChannels
import SixBirdsBH.Replica.Gravitational.BohrDecoderNorm

/-! The fixed top-two diary on the original hard-clipped scalar carrier.
The same preparation is used for every draw and every finite clock. -/
noncomputable section
open Matrix Finset MeasureTheory SixBirdsQGGR SixBirdsBH.Recovery SixBirdsBH.Evaporation
open scoped BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace SixBirdsBH.Replica.Gravitational

def bohrTopDiary {D : ℕ} (hD : 2 ≤ D) : Qubit ↪ Fin D :=
  ⟨fun r => ⟨D - 2 + r.val, by
      have hr : r.val < 2 := r.isLt
      omega⟩,
    fun r s h => Fin.ext (by
      have := congrArg Fin.val h
      change D - 2 + r.val = D - 2 + s.val at this
      omega)⟩

def hardBohrEnergy {D : ℕ} (a C : ℝ) (y : Fin D → ℝ) (i : Fin D) : ℝ :=
  C * (1 - min a (max (-a) (y i)) / a)

theorem hard_bohr_energy_nonneg {D : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (y : Fin D → ℝ) (i : Fin D) :
    0 ≤ hardBohrEnergy a C y i := by
  have h : min a (max (-a) (y i)) / a ≤ 1 :=
    (div_le_one ha).mpr (min_le_left _ _)
  exact mul_nonneg hC (sub_nonneg.mpr h)

/-- In the native spectral order the two preselected code slots are
exactly zero on the top-two clipping event. -/
theorem hard_bohr_top_diary_zero {D : ℕ} (hD : 2 ≤ D) {a C : ℝ} (ha : 0 < a)
    (y : Fin D → ℝ) (horder : Monotone y) (hclip : a ≤ y (bohrTopDiary hD 0)) :
    ∀ r, hardBohrEnergy a C y (bohrTopDiary hD r) = 0 := by
  intro r
  have hidx : bohrTopDiary hD 0 ≤ bohrTopDiary hD r := by
    change D - 2 + 0 ≤ D - 2 + r.val
    omega
  have h : a ≤ max (-a) (y (bohrTopDiary hD r)) :=
    (hclip.trans (horder hidx)).trans (le_max_right _ _)
  simp [hardBohrEnergy, min_eq_left h, ha.ne']

/-- The event contains two distinct zero-energy basis states. -/
theorem hard_bohr_ground_multiplicity {D : ℕ} (hD : 2 ≤ D) {a C : ℝ} (ha : 0 < a)
    (y : Fin D → ℝ) (horder : Monotone y) (hclip : a ≤ y (bohrTopDiary hD 0)) :
    2 ≤ Fintype.card {i // hardBohrEnergy a C y i = 0} := by
  classical
  let e : Qubit ↪ {i // hardBohrEnergy a C y i = 0} :=
    ⟨fun r => ⟨bohrTopDiary hD r, hard_bohr_top_diary_zero hD ha y horder hclip r⟩,
      fun r s h => (bohrTopDiary hD).injective (congrArg Subtype.val h)⟩
  simpa [Qubit] using Fintype.card_le_of_injective e e.injective

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- This is the actual reference/radiation marginal on the encoded Bell
diary, with the final source position traced out. Its normalization uses
the retaining instrument on every draw, independently of clipping. -/
def bohrDiaryRadiationDensity (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (code : Qubit ↪ I) (n : ℕ) :
    Density (Qubit × BohrRadiation E n) where
  matrix := bohrDarkRadiationMatrix E O g Ω δ code n
  positive := by
    let M : Matrix (Qubit × BohrRadiation E n) I ℂ := fun r i =>
      bohrRetainedFrame E O g Ω δ n (r.2, i) (code r.1)
    have h : bohrDarkRadiationMatrix E O g Ω δ code n = (1 / 2 : ℝ) • (M * Mᴴ) := by
      ext r s
      simp [bohrDarkRadiationMatrix, M, bohrRetainedFrame, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul]
    rw [h]
    exact (Matrix.posSemidef_self_mul_conjTranspose M).smul (by norm_num : 0 ≤ (1 / 2 : ℝ))
  trace_one := by
    let V := bohrRetainedFrame E O g Ω δ n
    have hnorm (r : Qubit) :
        (∑ p : BohrRadiation E n × I, V p (code r) * star (V p (code r))) = (1 : ℂ) := by
      have h := congrArg (fun A : Matrix I I ℂ => A (code r) (code r))
        (show Vᴴ * V = 1 from bohr_retained_frame_encoding E O g Ω hδ n)
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, mul_comm] using h
    simp only [bohrDarkRadiationMatrix, Matrix.trace, Matrix.diag, Fintype.sum_prod_type,
      ← Finset.mul_sum]
    change (1 / 2 : ℂ) * (∑ r : Qubit, ∑ b : BohrRadiation E n, ∑ i : I,
      V (b, i) (code r) * star (V (b, i) (code r))) = 1
    have hsum (r : Qubit) : (∑ b : BohrRadiation E n, ∑ i : I,
        V (b, i) (code r) * star (V (b, i) (code r))) = 1 :=
      (Fintype.sum_prod_type (fun p : BohrRadiation E n × I =>
        V p (code r) * star (V p (code r)))).symm.trans (hnorm r)
    simp_rw [hsum]
    norm_num [Qubit]

def bohrDiaryFidelity (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (code : Qubit ↪ I) (n : ℕ) {K : Type*} [Fintype K]
    (decoder : KrausFamily (BohrRadiation E n) Qubit K) : ℝ :=
  Access.bellOverlap ((decoder.withReference Qubit).apply (bohrDiaryRadiationDensity E O g Ω hδ code n))

/-- On every clipping draw a radiation-only decoder has one-quarter
Bell overlap, even when it knows the draw and arbitrarily many ticks. -/
theorem hard_bohr_top_diary_fidelity {D : ℕ} (hD : 2 ≤ D) {a C : ℝ} (ha : 0 < a)
    (hC : 0 ≤ C) (y : Fin D → ℝ) (horder : Monotone y)
    (hclip : a ≤ y (bohrTopDiary hD 0)) (O : Matrix (Fin D) (Fin D) ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) {K : Type*} [Fintype K]
    (decoder : KrausFamily (BohrRadiation (hardBohrEnergy a C y) n) Qubit K) :
    bohrDiaryFidelity (hardBohrEnergy a C y) O g Ω hδ (bohrTopDiary hD) n decoder = 1 / 4 := by
  have hρ : bohrDiaryRadiationDensity (hardBohrEnergy a C y) O g Ω hδ (bohrTopDiary hD) n =
      bohrDarkRadiationDensity (hardBohrEnergy a C y) O g Ω δ
        (hard_bohr_energy_nonneg ha hC y) (bohrTopDiary hD)
        (hard_bohr_top_diary_zero hD ha y horder hclip) n :=
    density_ext rfl
  unfold bohrDiaryFidelity
  rw [hρ]
  exact bohr_dark_radiation_decoder_fidelity _ O g Ω δ _ _ _ n decoder

private theorem hard_bohr_bell_overlap_le_one (ρ : Density (Qubit × Qubit)) :
    Access.bellOverlap ρ ≤ 1 := by
  let B := (bellDensity Qubit).matrix
  have hB : B * B = B := by
    change (vecMulVec (bellKet Qubit) (star (bellKet Qubit))) *
      (vecMulVec (bellKet Qubit) (star (bellKet Qubit))) =
        vecMulVec (bellKet Qubit) (star (bellKet Qubit))
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      _ = bellKet Qubit i * (∑ k, bellKet Qubit k * star (bellKet Qubit k)) *
          star (bellKet Qubit j) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [bellKet_normalized, mul_one]
  have hnorm : ‖B‖ ≤ 1 := by
    have hn := Matrix.l2_opNorm_conjTranspose_mul_self B
    rw [show Bᴴ = B from (bellDensity Qubit).positive.isHermitian.eq, hB] at hn
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (zero_lt_one.trans h)]
  have hρ : traceNorm ρ.matrix = 1 := by
    rw [traceNorm, CFC.abs_of_nonneg _ (Matrix.nonneg_iff_posSemidef.mpr ρ.positive), ρ.trace_one]
    simp
  have h := Replica.Scrambling.trace_pair_le_traceNorm B ρ.matrix
  rw [hρ, mul_one] at h
  exact h.trans hnorm

/-- Every measurable decoder selection for the fixed top-two code obeys
the exact mixture bound, at source-dependent finite clocks as well. -/
theorem hard_bohr_top_diary_averaged {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {D : ℕ} (hD : 2 ≤ D) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (y : S → Fin D → ℝ) (hy : Measurable y) (horder : ∀ s, Monotone (y s))
    (O : S → Matrix (Fin D) (Fin D) ℂ) (g Ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : S → ℕ) {K : S → Type*} [∀ s, Fintype (K s)]
    (decoder : ∀ s, KrausFamily (BohrRadiation (hardBohrEnergy a C (y s)) (n s)) Qubit (K s))
    (hF : Integrable (fun s => bohrDiaryFidelity (hardBohrEnergy a C (y s)) (O s) g Ω hδ
      (bohrTopDiary hD) (n s) (decoder s)) μ) :
    (∫ s, bohrDiaryFidelity (hardBohrEnergy a C (y s)) (O s) g Ω hδ
      (bohrTopDiary hD) (n s) (decoder s) ∂μ) ≤
      1 - (3 / 4) * μ.real {s | a ≤ y s (bohrTopDiary hD 0)} := by
  let A := {s | a ≤ y s (bohrTopDiary hD 0)}
  let F (s : S) :=
    bohrDiaryFidelity (hardBohrEnergy a C (y s)) (O s) g Ω hδ (bohrTopDiary hD) (n s) (decoder s)
  let G (s : S) := (1 : ℝ) - A.indicator (fun _ => 3 / 4) s
  have hA : MeasurableSet A := measurableSet_le measurable_const ((measurable_pi_apply _).comp hy)
  have hG : Integrable G μ :=
    (integrable_const 1).sub ((integrable_const (3 / 4 : ℝ)).indicator hA)
  have hle (s : S) : F s ≤ G s := by
    by_cases hs : s ∈ A
    · have h := hard_bohr_top_diary_fidelity hD ha hC (y s) (horder s) hs (O s) g Ω hδ
        (n s) (decoder s)
      change F s = _ at h
      rw [h]
      norm_num [G, Set.indicator_of_mem hs]
    · dsimp [G]
      rw [Set.indicator_of_notMem hs, sub_zero]
      exact hard_bohr_bell_overlap_le_one _
  calc
    _ = ∫ s, F s ∂μ := rfl
    _ ≤ ∫ s, G s ∂μ := integral_mono hF hG hle
    _ = _ := by
      dsimp [G]
      rw [integral_sub (integrable_const 1) ((integrable_const (3 / 4 : ℝ)).indicator hA),
        integral_indicator_const _ hA]
      simp [Measure.real, mul_comm, A]

#print axioms hard_bohr_top_diary_zero
#print axioms hard_bohr_ground_multiplicity
#print axioms bohrDiaryRadiationDensity
#print axioms hard_bohr_top_diary_fidelity
#print axioms hard_bohr_top_diary_averaged

end SixBirdsBH.Replica.Gravitational
