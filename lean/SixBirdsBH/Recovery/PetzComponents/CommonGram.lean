import SixBirdsBH.Recovery.PetzComponents.FiberCard
import SixBirdsBH.Recovery.PetzComponents.CompletedRecovery

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
open scoped Classical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open P2OriginalPauliCoset P2OriginalFiberCard P2OriginalCompletedRecovery

namespace P2OriginalCommonGram

theorem scaled_sum_pairing {I G H : Type*} [Fintype I] [Fintype G] [Fintype H]
    (v : ℂ) (P : G → CMatrix I I) (Q : H → CMatrix I I) :
    Matrix.trace ((v • ∑ g, P g)ᴴ * (v • ∑ h, Q h)) =
      (star v * v) * ∑ g, ∑ h, Matrix.trace ((P g)ᴴ * Q h) := by
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  ring

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem original_hilbert_dimensions (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (Fintype.card (Basis D) : ℂ) *
        ((Fintype.card (F → Bool) : ℂ) * Fintype.card (Basis Z)) =
      (Fintype.card (Basis (Selected (accessSet (order := order) c J))) : ℂ) *
        Fintype.card (Basis (Unselected (accessSet (order := order) c J))) := by
  have hs := Fintype.card_congr (physicalSeedEquiv (D := D) (F := F) (Z := Z))
  have ha := Fintype.card_congr (physicalSelectionChart (accessSet (order := order) c J))
  simp only [Fintype.card_prod] at hs ha
  have hf := Fintype.card_congr (flagWordEquiv F)
  have hnat : Fintype.card (Basis D) *
      (Fintype.card (F → Bool) * Fintype.card (Basis Z)) =
        Fintype.card (Basis (Selected (accessSet (order := order) c J))) *
          Fintype.card (Basis (Unselected (accessSet (order := order) c J))) := by
    rw [hf]
    exact hs.symm.trans ha
  exact_mod_cast hnat

theorem original_access_coefficient (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (Fintype.card (F → Bool) : ℂ)⁻¹ * (Fintype.card (Basis Z) : ℂ)⁻¹ *
        Fintype.card (Basis (Unselected (accessSet (order := order) c J))) =
      (Fintype.card (Basis D) : ℂ) /
        Fintype.card (Basis (Selected (accessSet (order := order) c J))) := by
  have hf : (Fintype.card (F → Bool) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : (Fintype.card (Basis Z) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha : (Fintype.card (Basis (Selected (accessSet (order := order) c J))) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hdim := original_hilbert_dimensions (order := order) c J
  field_simp [hf, hz, ha] <;> linear_combination -hdim

-- Same actual N and same actual cut as the parent, now summed over the ACTUAL fiber.
theorem source_pauli_survivor_expansion (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) :
    krausMap (accessEncodingChannel S c J).op p.matrix =
      ((Fintype.card (Basis D) : ℂ) /
        Fintype.card (Basis (Selected (accessSet (order := order) c J)))) •
      ∑ s : Survivor S c J p, (cutPauli S c J p s.val).leftPart.matrix := by
  classical
  let P := fun s : Z → Bool => (cutPauli S c J p s).rightPart.TrivialBits
  let G := fun s : Z → Bool => (cutPauli S c J p s).leftPart.matrix
  have hterm (s : Z → Bool) :
      (if P s then (Fintype.card (Basis (Unselected (accessSet (order := order) c J))) : ℂ) • G s else 0) =
        (Fintype.card (Basis (Unselected (accessSet (order := order) c J))) : ℂ) •
          (if P s then G s else 0) := by split_ifs <;> simp
  have hsum : (∑ s : Z → Bool, if P s then G s else 0) =
      ∑ s : Survivor S c J p, G s.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp [P]) G
  rw [access_pauli_expansion]
  simp_rw [show ∀ s, (if (cutPauli S c J p s).rightPart.TrivialBits then
      (Fintype.card (Basis (Unselected (accessSet (order := order) c J))) : ℂ) •
        (cutPauli S c J p s).leftPart.matrix else 0) =
      (Fintype.card (Basis (Unselected (accessSet (order := order) c J))) : ℂ) •
        (if P s then G s else 0) from hterm]
  rw [← Finset.smul_sum, smul_smul, original_access_coefficient, hsum]

theorem survivor_self_pairing (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) (s t : Survivor S c J p) :
    Matrix.trace ((cutPauli S c J p s.val).leftPart.matrixᴴ *
      (cutPauli S c J p t.val).leftPart.matrix) =
      if s = t then (Fintype.card (Basis (Selected (accessSet (order := order) c J))) : ℂ) else 0 := by
  classical
  by_cases he : s = t
  · subst t
    rw [if_pos rfl]
    exact accessible_column_hs_self S c J p s.val
  · rw [if_neg he]
    exact surviving_columns_orthogonal S c J p p s.val t.val s.property t.property
      (fun h => he (Subtype.ext h.2.2))

theorem source_pauli_cross_gram (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p q : Pauli D)
    (h : ¬ (p.x = q.x ∧ p.z = q.z)) :
    Matrix.trace ((krausMap (accessEncodingChannel S c J).op p.matrix)ᴴ *
      krausMap (accessEncodingChannel S c J).op q.matrix) = 0 := by
  simp only [source_pauli_survivor_expansion]
  rw [scaled_sum_pairing]
  have hz (s : Survivor S c J p) (t : Survivor S c J q) :
      Matrix.trace ((cutPauli S c J p s.val).leftPart.matrixᴴ *
        (cutPauli S c J q t.val).leftPart.matrix) = 0 :=
    surviving_columns_orthogonal S c J p q s.val t.val s.property t.property
      (fun he => h ⟨he.1, he.2.1⟩)
  simp_rw [hz]
  simp

-- This norm is computed before assuming or proving any common fiber size.
theorem source_pauli_self_gram (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) :
    Matrix.trace ((krausMap (accessEncodingChannel S c J).op p.matrix)ᴴ *
      krausMap (accessEncodingChannel S c J).op p.matrix) =
      ((Fintype.card (Basis D) : ℂ)^2 /
        Fintype.card (Basis (Selected (accessSet (order := order) c J)))) *
          Fintype.card (Survivor S c J p) := by
  classical
  simp only [source_pauli_survivor_expansion]
  rw [scaled_sum_pairing]
  simp_rw [survivor_self_pairing]
  have hdiag : (∑ s : Survivor S c J p, ∑ t : Survivor S c J p,
      if s = t then (Fintype.card (Basis (Selected (accessSet (order := order) c J))) : ℂ) else 0) =
      (Fintype.card (Survivor S c J p) : ℂ) *
        Fintype.card (Basis (Selected (accessSet (order := order) c J))) := by simp
  rw [hdiag]
  have ha : (Fintype.card (Basis (Selected (accessSet (order := order) c J))) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hc : star ((Fintype.card (Basis D) : ℂ) /
      Fintype.card (Basis (Selected (accessSet (order := order) c J)))) =
      (Fintype.card (Basis D) : ℂ) /
        Fintype.card (Basis (Selected (accessSet (order := order) c J))) := by simp
  rw [hc]
  field_simp [ha] <;> ring

theorem original_uniform_output_scaled (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (accessMarginal (coherentScheduleState S c J)).matrix =
      (Fintype.card (Basis D) : ℂ)⁻¹ •
        krausMap (accessEncodingChannel S c J).op (identityPauli D).matrix := by
  have hm : (maximallyMixed (Basis D)).matrix =
      (Fintype.card (Basis D) : ℂ)⁻¹ • (1 : CMatrix (Basis D) (Basis D)) := by
    ext i j
    by_cases h : i = j <;>
      simp [maximallyMixed, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, h]
  have he := congrArg Density.matrix (original_uniform_output S c J)
  change krausMap (accessEncodingChannel S c J).op (maximallyMixed (Basis D)).matrix = _ at he
  rw [hm, krausMap_smul] at he
  rw [identityPauli_matrix]
  exact he.symm

theorem original_uniform_output_hs (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    Matrix.trace ((accessMarginal (coherentScheduleState S c J)).matrixᴴ *
      (accessMarginal (coherentScheduleState S c J)).matrix) =
      (Fintype.card (Survivor S c J (identityPauli D)) : ℂ) /
        Fintype.card (Basis (Selected (accessSet (order := order) c J))) := by
  simp only [original_uniform_output_scaled]
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.trace_smul, source_pauli_self_gram]
  have hd : (Fintype.card (Basis D) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha : (Fintype.card (Basis (Selected (accessSet (order := order) c J))) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hc : star ((Fintype.card (Basis D) : ℂ)⁻¹) =
      (Fintype.card (Basis D) : ℂ)⁻¹ := by simp
  rw [hc]
  simp only [smul_eq_mul]
  field_simp [hd, ha] <;> ring

-- Alpha comes from the SAME actual canonical flat output, not a chosen h/a field.
theorem originalAlpha_fiber_ratio (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (originalAlpha S c J : ℂ) =
      (Fintype.card (Survivor S c J (identityPauli D)) : ℂ) /
        Fintype.card (Basis (Selected (accessSet (order := order) c J))) := by
  have he : Matrix.trace ((accessMarginal (coherentScheduleState S c J)).matrixᴴ *
      (accessMarginal (coherentScheduleState S c J)).matrix) = (originalAlpha S c J : ℂ) := by
    rw [(accessMarginal (coherentScheduleState S c J)).positive.isHermitian.eq,
      originalAlpha_flat, Matrix.trace_smul, (accessMarginal (coherentScheduleState S c J)).trace_one] <;> simp
  exact he.symm.trans (original_uniform_output_hs S c J)

theorem original_surviving_self_gram (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) (s0 : Z → Bool)
    (hs0 : (cutPauli S c J p s0).rightPart.TrivialBits) :
    Matrix.trace ((krausMap (accessEncodingChannel S c J).op p.matrix)ᴴ *
      krausMap (accessEncodingChannel S c J).op p.matrix) =
        (Fintype.card (Basis D) : ℂ)^2 * (originalAlpha S c J : ℂ) := by
  rw [source_pauli_self_gram, nonempty_fiber_card S c J p s0 hs0, originalAlpha_fiber_ratio]
  ring

theorem original_empty_self_gram (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D)
    (hn : ¬ ∃ s : Z → Bool, (cutPauli S c J p s).rightPart.TrivialBits) :
    Matrix.trace ((krausMap (accessEncodingChannel S c J).op p.matrix)ᴴ *
      krausMap (accessEncodingChannel S c J).op p.matrix) = 0 := by
  have he : IsEmpty (Survivor S c J p) := ⟨fun s => hn ⟨s.val, s.property⟩⟩
  rw [source_pauli_self_gram, Fintype.card_eq_zero_iff.mpr he, Nat.cast_zero, mul_zero]

theorem original_self_gram_classification (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : Pauli D) :
    Matrix.trace ((krausMap (accessEncodingChannel S c J).op p.matrix)ᴴ *
      krausMap (accessEncodingChannel S c J).op p.matrix) =
      if ∃ s : Z → Bool, (cutPauli S c J p s).rightPart.TrivialBits then
        (Fintype.card (Basis D) : ℂ)^2 * (originalAlpha S c J : ℂ) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact original_surviving_self_gram S c J p s hs
  · exact original_empty_self_gram S c J p h

theorem original_relative_gram_scale_pos (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    0 < (Fintype.card (Basis D) : ℝ) * originalAlpha S c J := by
  exact mul_pos (by positivity) (originalAlpha_pos S c J)

end P2OriginalCommonGram

#print axioms P2OriginalCommonGram.scaled_sum_pairing
#print axioms P2OriginalCommonGram.original_hilbert_dimensions
#print axioms P2OriginalCommonGram.original_access_coefficient
#print axioms P2OriginalCommonGram.source_pauli_survivor_expansion
#print axioms P2OriginalCommonGram.survivor_self_pairing
#print axioms P2OriginalCommonGram.source_pauli_cross_gram
#print axioms P2OriginalCommonGram.source_pauli_self_gram
#print axioms P2OriginalCommonGram.original_uniform_output_scaled
#print axioms P2OriginalCommonGram.original_uniform_output_hs
#print axioms P2OriginalCommonGram.originalAlpha_fiber_ratio
#print axioms P2OriginalCommonGram.original_surviving_self_gram
#print axioms P2OriginalCommonGram.original_empty_self_gram
#print axioms P2OriginalCommonGram.original_self_gram_classification
#print axioms P2OriginalCommonGram.original_relative_gram_scale_pos
