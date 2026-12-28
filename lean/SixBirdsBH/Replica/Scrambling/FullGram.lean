import SixBirdsBH.Replica.Scrambling.Frames
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Topology.Algebra.Star.Unitary

/-! Actual polar whitening of square full-rank frames and the relative
unitary specified by their retained Gram blocks. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR MeasureTheory
open SixBirdsBH.Evaporation SixBirdsBH.Limits.NativeWordSource

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance matrixMeasurable (P Q : Type*) : MeasurableSpace (CMatrix P Q) := borel _
local instance matrixBorel (P Q : Type*) : BorelSpace (CMatrix P Q) := ⟨rfl⟩

theorem matrix_unitary_norm_le_one (U : Matrix.unitaryGroup I ℂ) : ‖U.val‖ ≤ 1 := by
  have hone : ‖(1 : CMatrix I I)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp)
  have hnorm : ‖U.val‖ * ‖U.val‖ = ‖(1 : CMatrix I I)‖ := by
    rw [← CStarRing.norm_star_mul_self, U.property.1]
  nlinarith [norm_nonneg U.val]

theorem matrixUnitary_compact : CompactSpace (Matrix.unitaryGroup I ℂ) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : CMatrix I I) 1).of_isClosed_subset isClosed_unitary ?_
  intro U hU
  simpa only [Metric.mem_closedBall, dist_zero_right] using matrix_unitary_norm_le_one ⟨U, hU⟩

/-- Positive-root normalization from the observed diagonal Gram block. -/
def inverseGramRoot (G : CMatrix I I) : CMatrix I I := (CFC.sqrt (crossGram G G))⁻¹

private theorem crossGram_posDef (G : CMatrix I I) (hG : IsUnit G) : (crossGram G G).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self G (Matrix.mulVec_injective_iff_isUnit.mpr hG)

theorem inverseGramRoot_hermitian (G : CMatrix I I) : (inverseGramRoot G).IsHermitian := by
  apply Matrix.IsHermitian.inv
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (crossGram G G))).1

theorem inverseGramRoot_whitens (G : CMatrix I I) (hG : IsUnit G) :
    inverseGramRoot G * crossGram G G * inverseGramRoot G = 1 := by
  let S := CFC.sqrt (crossGram G G)
  have hp := crossGram_posDef G hG
  have hS : IsUnit S := (IsStrictlyPositive.sqrt hp.isStrictlyPositive).2
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hs : S * S = crossGram G G := CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  change S⁻¹ * crossGram G G * S⁻¹ = _
  rw [← hs, ← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet]

def polarFrame (G : CMatrix I I) : CMatrix I I := G * inverseGramRoot G

theorem polarFrame_encoding (G : CMatrix I I) (hG : IsUnit G) : IsEncoding (polarFrame G) :=
  normalizedFrame_isEncoding G (inverseGramRoot G) (inverseGramRoot_hermitian G).eq
    (inverseGramRoot_whitens G hG)

/-- The literal full-Gram observable with the positive inverse square
roots, using both diagonal blocks and the retained cross block. -/
def fullGramUnitary (G H : CMatrix I I) : CMatrix I I :=
  relativeFrame G H (inverseGramRoot G) (inverseGramRoot H)

theorem fullGramUnitary_polar (G H : CMatrix I I) :
    fullGramUnitary G H = (polarFrame G)ᴴ * polarFrame H :=
  relativeFrame_eq_normalized G H _ _ (inverseGramRoot_hermitian G).eq

theorem fullGramUnitary_isUnitary (G H : CMatrix I I) (hG : IsUnit G) (hH : IsUnit H) :
    (fullGramUnitary G H)ᴴ * fullGramUnitary G H = 1 ∧
      fullGramUnitary G H * (fullGramUnitary G H)ᴴ = 1 :=
  relativeFrame_unitary G H _ _ (inverseGramRoot_hermitian G).eq
    (polarFrame_encoding G hG) (polarFrame_encoding H hH)

/-- Left multiplication acts on the polar factor itself, keeping its Gram
block fixed. This is the equivariance needed for the pushforward law. -/
theorem polarFrame_left (U G : CMatrix I I) (hU : IsEncoding U) :
    polarFrame (U * G) = U * polarFrame G := by
  have h := crossGram_common_isometry G G U hU
  simp only [polarFrame, inverseGramRoot, h, Matrix.mul_assoc]

theorem fullGramUnitary_common_left (U G H : CMatrix I I) (hU : IsEncoding U) :
    fullGramUnitary (U * G) (U * H) = fullGramUnitary G H := by
  unfold fullGramUnitary inverseGramRoot
  rw [crossGram_common_isometry G G U hU, crossGram_common_isometry H H U hU,
    relativeFrame_common_gauge _ _ _ _ U hU]

private theorem adjugate_continuous : Continuous (Matrix.adjugate : CMatrix I I → CMatrix I I) := by
  apply continuous_matrix
  intro i j
  simp only [Matrix.adjugate_apply]
  exact (continuous_id.matrix_updateRow j continuous_const).matrix_det

private theorem matrix_inverse_measurable : Measurable (fun M : CMatrix I I => M⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul adjugate_continuous.measurable

private theorem inverseGramRoot_measurable : Measurable (inverseGramRoot (I:=I)) := by
  letI : CStarAlgebra (CMatrix I I) := {}
  have hg : Continuous (fun G : CMatrix I I => crossGram G G) := by unfold crossGram; fun_prop
  have hs : Continuous (fun G : CMatrix I I => CFC.sqrt (crossGram G G)) :=
    CFC.continuousOn_sqrt.comp_continuous hg (fun G =>
      (Matrix.posSemidef_conjTranspose_mul_self G).nonneg)
  exact matrix_inverse_measurable.comp hs.measurable

theorem polarFrame_measurable : Measurable (polarFrame (I:=I)) :=
  measurable_id.mul inverseGramRoot_measurable

theorem fullGramUnitary_measurable : Measurable (fun p : CMatrix I I × CMatrix I I =>
    fullGramUnitary p.1 p.2) := by
  simp_rw [fullGramUnitary_polar]
  have hc : Continuous (fun M : CMatrix I I => Mᴴ) := continuous_id.matrix_conjTranspose
  exact (hc.measurable.comp (polarFrame_measurable.comp measurable_fst)).mul
    (polarFrame_measurable.comp measurable_snd)

def phaseClose (η : ℝ) (M U : CMatrix I I) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ‖M - z • U‖ < η

theorem phaseClose_open (η : ℝ) (M : CMatrix I I) :
    IsOpen {U | phaseClose η M U} := by
  have he : {U | phaseClose η M U} =
      ⋃ z : {z : ℂ // ‖z‖ = 1}, {U | ‖M - z.val • U‖ < η} := by
    ext U
    simp [phaseClose]
  rw [he]
  exact isOpen_iUnion (fun _ => isOpen_lt (by fun_prop) continuous_const)

private theorem phaseClose_smul (η : ℝ) (M U : CMatrix I I) (w : ℂ) (hw : ‖w‖ = 1) :
    phaseClose η M (w • U) ↔ phaseClose η M U := by
  have hw₀ : w ≠ 0 := by
    intro h
    simp [h] at hw
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨z * w, by simp [norm_mul, hz, hw], by simpa [smul_smul] using h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z / w, by simp [norm_div, hz, hw], by simpa [smul_smul, div_mul_cancel₀ _ hw₀] using h⟩

/-- Choose the first qualifying word in a supplied finite operator-norm net
up to phase. The chosen index is measurable and unchanged under phase. -/
theorem measurable_native_net_selector {W : Type*} [Fintype W] [DecidableEq W]
    (η : ℝ) {k : ℕ} (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
    (cover : ∀ U : {U : CMatrix (Basis W) (Basis W) // IsEncoding U},
      ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖nativeWordMatrix (word i) - z • U.val‖ < η) :
    ∃ choice : {U : CMatrix (Basis W) (Basis W) // IsEncoding U} → Fin k,
      Measurable choice ∧
      (∀ U, (∃ z : ℂ, ‖z‖ = 1 ∧ ‖nativeWordMatrix (word (choice U)) - z • U.val‖ < η) ∧
        ∀ j < choice U, ¬ ∃ z : ℂ, ‖z‖ = 1 ∧ ‖nativeWordMatrix (word j) - z • U.val‖ < η) ∧
      ∀ U V {z : ℂ}, ‖z‖ = 1 → V.val = z • U.val → choice V = choice U := by
  classical
  let candidates (U : {U : CMatrix (Basis W) (Basis W) // IsEncoding U}) : Finset (Fin k) :=
    Finset.univ.filter (fun i => phaseClose η (nativeWordMatrix (word i)) U.val)
  have hn (U : {U : CMatrix (Basis W) (Basis W) // IsEncoding U}) : (candidates U).Nonempty := by
    obtain ⟨i, hi⟩ := cover U
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let choice (U : {U : CMatrix (Basis W) (Basis W) // IsEncoding U}) := (candidates U).min' (hn U)
  have hchosen (U : {U : CMatrix (Basis W) (Basis W) // IsEncoding U}) :
      phaseClose η (nativeWordMatrix (word (choice U))) U.val := by
    have hm : choice U ∈ candidates U := Finset.min'_mem _ _
    exact (Finset.mem_filter.mp hm).2
  have hfirst (U : {U : CMatrix (Basis W) (Basis W) // IsEncoding U}) (j : Fin k)
      (hj : j < choice U) : ¬ phaseClose η (nativeWordMatrix (word j)) U.val := by
    intro h
    exact not_le_of_gt hj ((candidates U).min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hphase (U V : {U : CMatrix (Basis W) (Basis W) // IsEncoding U}) {z : ℂ}
      (hz : ‖z‖ = 1) (hV : V.val = z • U.val) : choice V = choice U := by
    have hc : candidates V = candidates U := by
      ext i
      simp [candidates, hV, phaseClose_smul η _ _ z hz]
    apply le_antisymm
    · apply (candidates V).min'_le
      rw [hc]
      exact Finset.min'_mem _ _
    · apply (candidates U).min'_le
      rw [← hc]
      exact Finset.min'_mem _ _
  refine ⟨choice, measurable_to_countable ?_, fun U => ⟨hchosen U, hfirst U⟩, hphase⟩
  intro i
  have he : choice ⁻¹' {choice i} =
      {U | phaseClose η (nativeWordMatrix (word (choice i))) U.val} ∩
        ⋂ j : {j // j < choice i}, {U | ¬ phaseClose η (nativeWordMatrix (word j.val)) U.val} := by
    ext U
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro h
      rw [← h]
      exact ⟨hchosen U, fun j => hfirst U j.val j.property⟩
    · intro h
      apply le_antisymm
      · exact (candidates U).min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)
      · exact le_of_not_gt (fun hl => h.2 ⟨choice U, hl⟩ (hchosen U))
  rw [he]
  exact (((phaseClose_open η _).preimage continuous_subtype_val).measurableSet).inter
    (MeasurableSet.iInter (fun _ => ((phaseClose_open η _).preimage continuous_subtype_val).measurableSet.compl))

#print axioms fullGramUnitary_polar
#print axioms fullGramUnitary_isUnitary
#print axioms polarFrame_left
#print axioms fullGramUnitary_common_left
#print axioms polarFrame_measurable
#print axioms fullGramUnitary_measurable
#print axioms measurable_native_net_selector

end SixBirdsBH.Replica.Scrambling
