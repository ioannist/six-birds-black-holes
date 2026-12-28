import SixBirdsBH.Replica.Gravitational.BohrTaggedSmallTick

/-! A classical fractional tag on each positive-frequency register
value, with failures and vacuum retained in the complete instrument. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Recovery
open scoped BigOperators Matrix

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

def bohrTagWeight {F : Type*} (tag : F → ℝ) : Bool × Option F → ℝ
  | (yes, label) =>
    let w := label.elim 0 tag
    if yes then w else 1 - w

def bohrTaggedOperation (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (tag : EmissionFrequency E → ℝ) (record : Bool × Option (EmissionFrequency E)) :
    Matrix I I ℂ :=
  (Real.sqrt (bohrTagWeight tag record) : ℂ) • finiteEmissionOperations E O g Ω δ record.2

private theorem bohr_fractional_tag_gram {w : ℝ} (hw : 0 ≤ w) (A : Matrix I I ℂ) :
    ((Real.sqrt w : ℂ) • A)ᴴ * ((Real.sqrt w : ℂ) • A) = (w : ℂ) • (Aᴴ * A) := by
  have hr : (Real.sqrt w : ℂ) * (Real.sqrt w : ℂ) = (w : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hw
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hr]

/-- Refining each original label by a Bernoulli tag is itself a
trace-preserving quantum instrument. All original frequency labels
remain in both recorded branches. -/
def bohrTaggedInstrument (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (tag : EmissionFrequency E → ℝ) (htag : ∀ k, tag k ∈ Set.Icc (0 : ℝ) 1) :
    KrausFamily I I (Bool × Option (EmissionFrequency E)) where
  op := bohrTaggedOperation E O g Ω δ tag
  complete := by
    let A := finiteEmissionOperations E O g Ω δ
    have hw (k : Option (EmissionFrequency E)) : k.elim 0 tag ∈ Set.Icc (0 : ℝ) 1 := by
      cases k with
      | none => exact ⟨le_rfl, zero_le_one⟩
      | some k => exact htag k
    rw [Fintype.sum_prod_type_right]
    have hsum (k : Option (EmissionFrequency E)) :
        ∑ b : Bool, (bohrTaggedOperation E O g Ω δ tag (b, k))ᴴ *
          bohrTaggedOperation E O g Ω δ tag (b, k) = (A k)ᴴ * A k := by
      have hN := bohr_fractional_tag_gram (sub_nonneg.mpr (hw k).2) (A k)
      have hY := bohr_fractional_tag_gram (hw k).1 (A k)
      simp only [Fintype.sum_bool, bohrTaggedOperation, bohrTagWeight, Bool.false_eq_true,
        if_false, if_true, A, hN, hY]
      rw [← add_smul]
      simp
    simp only [hsum]
    exact finite_emission_complete E O g Ω hδ

/-- Summing the YES branch of the refinement gives precisely the
unnormalized tagged CP map of the infinitesimal rate calculation. -/
theorem bohr_tagged_yes_return (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (tag : EmissionFrequency E → ℝ)
    (htag : ∀ k, tag k ∈ Set.Icc (0 : ℝ) 1) (X : Matrix I I ℂ) :
    krausMap (fun k => (bohrTaggedInstrument E O g Ω hδ tag htag).op (true, k)) X =
      bohrTagMap (fun k => finiteEmissionOperations E O g Ω δ (some k)) tag X := by
  unfold krausMap bohrTagMap
  rw [Fintype.sum_option]
  have hv : (bohrTaggedInstrument E O g Ω hδ tag htag).op (true, none) = 0 := by
    simp [bohrTaggedInstrument, bohrTaggedOperation, bohrTagWeight]
  simp only [hv, Matrix.zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  simp [bohrTaggedInstrument, bohrTaggedOperation, bohrTagWeight, Matrix.conjTranspose_smul,
    smul_smul, Real.mul_self_sqrt (htag k).1]

#print axioms bohrTaggedInstrument
#print axioms bohr_tagged_yes_return

end SixBirdsBH.Replica.Gravitational
