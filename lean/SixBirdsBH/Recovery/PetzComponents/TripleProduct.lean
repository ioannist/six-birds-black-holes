import SixBirdsBH.Recovery.PetzComponents.CommonGram
import SixBirdsBH.Recovery.PetzComponents.GoodAdjoint
import SixBirdsBH.Access.PauliTomography

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
open scoped Classical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Access P2OriginalPauliCoset P2OriginalFiberCard
open P2OriginalCompletedRecovery P2OriginalCommonGram P2OriginalGoodAdjoint

namespace P2OriginalTripleProduct

-- Phase ZERO is fixed independently of the desired source/Gram law.
def unsignedPauli {W : Type*} (s : W → Fin 4) : Pauli W :=
  ⟨0, fun w => decide (s w = 1 ∨ s w = 2), fun w => decide (s w = 2 ∨ s w = 3)⟩

def tensorPhase {W : Type*} [Fintype W] (s : W → Fin 4) : ℂ :=
  ∏ w, if s w = 2 then Complex.I else 1

theorem local_phase_return (a : Fin 4) :
    localPauli a = (if a = 2 then Complex.I else 1) •
      qubitPauli (decide (a = 1 ∨ a = 2)) (decide (a = 2 ∨ a = 3)) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff, localPauli, yMatrix, qubitPauli, xMatrix, zMatrix,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

theorem local_phase_unit (a : Fin 4) :
    star (if a = 2 then (Complex.I : ℂ) else 1) *
      (if a = 2 then (Complex.I : ℂ) else 1) = 1 := by
  fin_cases a <;> norm_num [Fin.ext_iff, Complex.star_def]

theorem local_bits_injective (a b : Fin 4)
    (hx : decide (a = 1 ∨ a = 2) = decide (b = 1 ∨ b = 2))
    (hz : decide (a = 2 ∨ a = 3) = decide (b = 2 ∨ b = 3)) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem unsigned_bits_iff (s t : W → Fin 4) :
    ((unsignedPauli s).x = (unsignedPauli t).x ∧
      (unsignedPauli s).z = (unsignedPauli t).z) ↔ s = t := by
  constructor
  · rintro ⟨hx, hz⟩
    funext w
    exact local_bits_injective (s w) (t w) (congrFun hx w) (congrFun hz w)
  · rintro rfl
    exact ⟨rfl, rfl⟩

-- The +i factor per Y is retained, with no global phaseIndex arithmetic.
theorem pauliTensor_phase_return (s : W → Fin 4) :
    pauliTensor s = tensorPhase s • (unsignedPauli s).matrix := by
  unfold pauliTensor
  simp_rw [local_phase_return]
  rw [tensor_matrix_smul]
  simp only [tensorPhase, unsignedPauli, Pauli.matrix, phase, Fin.val_zero, pow_zero, one_smul]

theorem tensorPhase_unit (s : W → Fin 4) : star (tensorPhase s) * tensorPhase s = 1 := by
  unfold tensorPhase
  have he : star (∏ w, if s w = 2 then (Complex.I : ℂ) else 1) =
      ∏ w, star (if s w = 2 then (Complex.I : ℂ) else 1) :=
    map_prod (starRingEnd ℂ) _ Finset.univ
  rw [he, ← Finset.prod_mul_distrib]
  simp only [local_phase_unit, Finset.prod_const_one]

theorem trace_smul_pairing {I : Type*} [Fintype I]
    (u v : ℂ) (P Q : CMatrix I I) :
    Matrix.trace ((u • P)ᴴ * (v • Q)) =
      (star u * v) * Matrix.trace (Pᴴ * Q) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul]
  rfl

theorem unsigned_hs_pairing (s t : W → Fin 4) :
    Matrix.trace ((unsignedPauli s).matrixᴴ * (unsignedPauli t).matrix) =
      if s = t then (Fintype.card (Basis W) : ℂ) else 0 := by
  rw [Pauli.hs_trace]
  simp only [unsigned_bits_iff]
  simp [unsignedPauli, phase]

theorem tensor_hs_pairing (s t : W → Fin 4) :
    Matrix.trace ((pauliTensor s)ᴴ * pauliTensor t) =
      if s = t then (Fintype.card (Basis W) : ℂ) else 0 := by
  rw [pauliTensor_phase_return, pauliTensor_phase_return, trace_smul_pairing, unsigned_hs_pairing]
  by_cases he : s = t
  · subst t
    rw [if_pos rfl, tensorPhase_unit, one_mul]
  · rw [if_neg he, mul_zero]

theorem tensor_trace_pairing (s t : W → Fin 4) :
    Matrix.trace (pauliTensor s * pauliTensor t) =
      if s = t then (Fintype.card (Basis W) : ℂ) else 0 := by
  simpa only [pauli_tensor_hermitian] using tensor_hs_pairing s t

-- Canonical reconstruction is consumed on ALL complex matrices, not only states.
theorem matrix_eq_of_tensor_traces (P Q : CMatrix (Basis W) (Basis W))
    (he : ∀ s : W → Fin 4, Matrix.trace (pauliTensor s * P) = Matrix.trace (pauliTensor s * Q)) :
    P = Q := by
  have hs := congrArg (fun f : (W → Fin 4) → ℂ => ∑ s, f s • pauliTensor s) (funext he)
  dsimp only at hs
  rw [pauli_matrix_reconstruction, pauli_matrix_reconstruction] at hs
  have hd : (Fintype.card (Basis W) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (smul_right_injective _ hd) hs

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def originalAccess (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) := krausMap (accessEncodingChannel S c J).op

def originalAdjoint (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :=
  krausMap (fun k => ((accessEncodingChannel S c J).op k)ᴴ)

def originalScale (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : ℂ :=
  (Fintype.card (Basis D) : ℂ) * (originalAlpha S c J : ℂ)

def Alive (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (s : D → Fin 4) : Prop :=
  ∃ z : Z → Bool, (cutPauli S c J (unsignedPauli s) z).rightPart.TrivialBits

theorem originalScale_ne_zero (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : originalScale S c J ≠ 0 :=
  original_coefficient_ne_zero S c J

theorem original_tensor_gram (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (s t : D → Fin 4) :
    Matrix.trace ((originalAccess S c J (pauliTensor s))ᴴ *
      originalAccess S c J (pauliTensor t)) =
      if s = t then
        (if Alive S c J s then (Fintype.card (Basis D) : ℂ)^2 * (originalAlpha S c J : ℂ) else 0)
      else 0 := by
  classical
  simp only [originalAccess, pauliTensor_phase_return, krausMap_smul]
  rw [trace_smul_pairing]
  by_cases he : s = t
  · subst t
    rw [if_pos rfl, tensorPhase_unit, one_mul]
    have hgram := original_self_gram_classification S c J (unsignedPauli s)
    by_cases hs : Alive S c J s
    · have hz : ∃ z : Z → Bool,
          (cutPauli S c J (unsignedPauli s) z).rightPart.TrivialBits := hs
      rw [if_pos hs]
      simpa only [if_pos hz] using hgram
    · have hz : ¬ ∃ z : Z → Bool,
          (cutPauli S c J (unsignedPauli s) z).rightPart.TrivialBits := hs
      rw [if_neg hs]
      simpa only [if_neg hz] using hgram
  · rw [if_neg he]
    have hb : ¬ ((unsignedPauli s).x = (unsignedPauli t).x ∧
        (unsignedPauli s).z = (unsignedPauli t).z) := fun h => he ((unsigned_bits_iff s t).mp h)
    rw [source_pauli_cross_gram S c J (unsignedPauli s) (unsignedPauli t) hb, mul_zero]

-- Empty ACTUAL survivor fiber gives zero output by the ACTUAL source expansion.
theorem original_lost_tensor (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (s : D → Fin 4) (hs : ¬ Alive S c J s) :
    originalAccess S c J (pauliTensor s) = 0 := by
  classical
  letI : IsEmpty (Survivor S c J (unsignedPauli s)) :=
    ⟨fun z => hs ⟨z.val, z.property⟩⟩
  rw [originalAccess, pauliTensor_phase_return, krausMap_smul, source_pauli_survivor_expansion]
  simp

-- No eigenvalue premise: all test coefficients follow from actual Gram entries.
theorem original_adjoint_access_tensor (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (s : D → Fin 4) :
    originalAdjoint S c J (originalAccess S c J (pauliTensor s)) =
      if Alive S c J s then originalScale S c J • pauliTensor s else 0 := by
  classical
  apply matrix_eq_of_tensor_traces
  intro t
  have ht := kraus_hs_pairing (accessEncodingChannel S c J).op
    (pauliTensor t) (originalAccess S c J (pauliTensor s))
  change Matrix.trace ((originalAccess S c J (pauliTensor t))ᴴ *
      originalAccess S c J (pauliTensor s)) =
    Matrix.trace ((pauliTensor t)ᴴ *
      originalAdjoint S c J (originalAccess S c J (pauliTensor s))) at ht
  rw [pauli_tensor_hermitian] at ht
  rw [← ht, original_tensor_gram]
  by_cases he : t = s <;> by_cases hs : Alive S c J s <;>
    simp [he, hs, originalScale, Matrix.mul_smul, Matrix.trace_smul,
      tensor_trace_pairing, smul_eq_mul] <;> ring

theorem original_triple_on_tensor (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (s : D → Fin 4) :
    originalAccess S c J (originalAdjoint S c J (originalAccess S c J (pauliTensor s))) =
      originalScale S c J • originalAccess S c J (pauliTensor s) := by
  classical
  rw [original_adjoint_access_tensor]
  by_cases hs : Alive S c J s
  · simp only [if_pos hs, originalAccess, krausMap_smul]
  · rw [if_neg hs, original_lost_tensor S c J s hs]
    simp [originalAccess, krausMap]

-- Full-complex NN†N=cN, earned by canonical matrix reconstruction.
theorem original_triple_product (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (P : CMatrix (Basis D) (Basis D)) :
    originalAccess S c J (originalAdjoint S c J (originalAccess S c J P)) =
      originalScale S c J • originalAccess S c J P := by
  classical
  have hd : (Fintype.card (Basis D) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (smul_right_injective _ hd)
  calc
    _ = originalAccess S c J (originalAdjoint S c J
        (originalAccess S c J ((Fintype.card (Basis D) : ℂ) • P))) := by
      simp only [originalAccess, originalAdjoint, krausMap_smul]
    _ = originalAccess S c J (originalAdjoint S c J
        (originalAccess S c J (∑ s : D → Fin 4, Matrix.trace (pauliTensor s * P) • pauliTensor s))) := by
      rw [pauli_matrix_reconstruction]
    _ = ∑ s : D → Fin 4, Matrix.trace (pauliTensor s * P) •
        originalAccess S c J (originalAdjoint S c J (originalAccess S c J (pauliTensor s))) := by
      simp only [originalAccess, originalAdjoint, krausMap_sum, krausMap_smul]
    _ = ∑ s : D → Fin 4, Matrix.trace (pauliTensor s * P) •
        (originalScale S c J • originalAccess S c J (pauliTensor s)) := by
      simp_rw [original_triple_on_tensor]
    _ = originalScale S c J • originalAccess S c J
        (∑ s : D → Fin 4, Matrix.trace (pauliTensor s * P) • pauliTensor s) := by
      simp only [originalAccess, krausMap_sum, krausMap_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro s _
      exact smul_comm _ _ _
    _ = (Fintype.card (Basis D) : ℂ) • (originalScale S c J • originalAccess S c J P) := by
      rw [pauli_matrix_reconstruction]
      simp only [originalAccess, krausMap_smul]
      exact smul_comm _ _ _

theorem actual_channel_triple_product (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (P : CMatrix (Basis D) (Basis D)) :
    krausMap (accessEncodingChannel S c J).op
      (krausMap (fun k => ((accessEncodingChannel S c J).op k)ᴴ)
        (krausMap (accessEncodingChannel S c J).op P)) =
      ((Fintype.card (Basis D) : ℂ) * (originalAlpha S c J : ℂ)) •
        krausMap (accessEncodingChannel S c J).op P :=
  original_triple_product S c J P

end P2OriginalTripleProduct

#print axioms P2OriginalTripleProduct.unsignedPauli
#print axioms P2OriginalTripleProduct.tensorPhase
#print axioms P2OriginalTripleProduct.local_phase_return
#print axioms P2OriginalTripleProduct.local_phase_unit
#print axioms P2OriginalTripleProduct.local_bits_injective
#print axioms P2OriginalTripleProduct.unsigned_bits_iff
#print axioms P2OriginalTripleProduct.pauliTensor_phase_return
#print axioms P2OriginalTripleProduct.tensorPhase_unit
#print axioms P2OriginalTripleProduct.trace_smul_pairing
#print axioms P2OriginalTripleProduct.unsigned_hs_pairing
#print axioms P2OriginalTripleProduct.tensor_hs_pairing
#print axioms P2OriginalTripleProduct.tensor_trace_pairing
#print axioms P2OriginalTripleProduct.matrix_eq_of_tensor_traces
#print axioms P2OriginalTripleProduct.originalAccess
#print axioms P2OriginalTripleProduct.originalAdjoint
#print axioms P2OriginalTripleProduct.originalScale
#print axioms P2OriginalTripleProduct.Alive
#print axioms P2OriginalTripleProduct.originalScale_ne_zero
#print axioms P2OriginalTripleProduct.original_tensor_gram
#print axioms P2OriginalTripleProduct.original_lost_tensor
#print axioms P2OriginalTripleProduct.original_adjoint_access_tensor
#print axioms P2OriginalTripleProduct.original_triple_on_tensor
#print axioms P2OriginalTripleProduct.original_triple_product
#print axioms P2OriginalTripleProduct.actual_channel_triple_product
