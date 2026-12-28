import SixBirdsBH.Decoding.ClassicalNativeWord
import SixBirdsBH.Decoding.PartialCutCoherentCompiler
import SixBirdsBH.Decoding.NativeClassicalOutput.Return

/-! Actual original-source classical all-control compiler. It uses ONLY the
classical source criterion, and one common code for every diary/formation row.
The coherent compiler contributes only independently proved coordinate-axis
matrix identities; no CoherentSuccess premise is used. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.PartialCutClassicalCompiler
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Decoding.MultiAncilla
open SixBirdsBH.Decoding.ClassicalNativeWord
open SixBirdsBH.Decoding.PartialCutCoherentCompiler
open SixBirdsBH.Decoding.NativeClassicalOutput

universe u
variable {W D : Type u} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

/-- Real zero preparation, not a supplied fresh-bit outcome, discharges
the additional Z-control factor in the kickback input observable. -/
theorem prepared_kickback_eigen (ρ : Density (Basis W))
    (P : CMatrix (Basis W) (Basis W)) (d : D) (ell : ℂ)
    (hP : P * ρ.matrix = ell • ρ.matrix) :
    (globalRadiation (D:=D) P * globalAxis true d) *
        (namedPreparationDensity (D:=D) ρ).matrix =
      ell • (namedPreparationDensity (D:=D) ρ).matrix := by
  rw [globalAxis_register, registerPauli_single_matrix]
  exact named_preparation_product_eigen ρ P (CliffordGate.single .z d).matrix ell hP
    (singletonZ_vacuum_left_fixed d)

theorem native_classical_code_bound (word : List (CliffordGate (W ⊕ D)))
    (bound : ℕ) (hbound : word.length ≤ bound) :
    (nativeClassicalCode word).1.val = Fintype.card D ∧
    multiGateCount (nativeClassicalCode word).2.1.val ≤ bound ∧
    multiMeasurementRounds (nativeClassicalCode word).2.1.val ≤ 1 ∧
    multiDepth (nativeClassicalCode word).2.1.val ≤ bound + 1 ∧
    multiTCount (nativeClassicalCode word).2.1.val = 0 := by
  classical
  have hb := native_classical_bill word
  refine ⟨hb.1, hb.2.1.trans_le hbound, ?_, ?_, hb.2.2.2.2.2⟩
  · rw [hb.2.2.2.1]
    split_ifs <;> omega
  · rw [hb.2.2.2.2.1]
    split_ifs <;> omega

variable {F Z : Type u} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def originalClassicalWord (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) :=
  classicalWord (fun d => classicalRadiationZ S c J hs d)

def originalClassicalCode (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) :=
  nativeClassicalCode (originalClassicalWord S c J hs)

def classicalGateBound (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) :=
  Fintype.card D * (4 * Fintype.card (Selected (accessSet (order:=order) c J)) + 3)

theorem original_classical_word_bound (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) :
    (originalClassicalWord S c J hs).length ≤ classicalGateBound (order:=order) c J :=
  classicalWord_bound _

theorem original_classical_word_intertwines (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    cliffordCircuitMatrix (originalClassicalWord S c J hs) *
        (globalRadiation (D:=D) (classicalRadiationZ S c J hs d).matrix * globalAxis true d) =
      tensorOnSum (1 : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _)
        (CliffordGate.single .z d).matrix * cliffordCircuitMatrix (originalClassicalWord S c J hs) := by
  have h := classicalWord_intertwines (fun e => classicalRadiationZ S c J hs e)
    (fun e => classicalRadiationZ_hermitian S c J hs e)
    (fun e f => classicalRadiationZ_commute S c J hs e f) d
  calc
    _ = globalAxis true d * cliffordCircuitMatrix (originalClassicalWord S c J hs) := h
    _ = _ := by
      rw [globalAxis_register, registerPauli_single_matrix]
      rfl

/-- The returned code depends only on S/c/J and the recovered static frame,
never on the unknown diary or formation VALUE. -/
theorem original_classical_code_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J)
    (diary : D → Bool) (formation : F → Bool) :
    codeReadout (originalClassicalCode S c J hs) (classicalAccessDensity S c J diary formation) =
      FiniteLaw.point diary := by
  apply native_classical_from_prepared_eigen (originalClassicalWord S c J hs)
    (classicalAccessDensity S c J diary formation) diary
    (fun d => globalRadiation (D:=D) (classicalRadiationZ S c J hs d).matrix * globalAxis true d)
  · intro d
    exact prepared_kickback_eigen _ _ d _
      (classicalRadiationZ_source_eigen S c J hs d diary formation)
  · intro d
    exact original_classical_word_intertwines S c J hs d

theorem original_classical_code_bill (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) :
    (originalClassicalCode S c J hs).1.val = Fintype.card D ∧
    multiGateCount (originalClassicalCode S c J hs).2.1.val ≤ classicalGateBound (order:=order) c J ∧
    multiMeasurementRounds (originalClassicalCode S c J hs).2.1.val ≤ 1 ∧
    multiDepth (originalClassicalCode S c J hs).2.1.val ≤ classicalGateBound (order:=order) c J + 1 ∧
    multiTCount (originalClassicalCode S c J hs).2.1.val = 0 := by
  exact native_classical_code_bound (originalClassicalWord S c J hs) _
    (original_classical_word_bound S c J hs)

/-- Actual original finite Clifford classical compilation, with exact full
diary output and one common code over every original formation input. This
joint-measurement upper bound does not assert constant depth for many bits. -/
theorem original_classical_native_compiler (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) :
    ∃ depth ≤ classicalGateBound (order:=order) c J + 1,
    ∃ code : MultiCode (Selected (accessSet (order:=order) c J)) (D → Bool) (Fintype.card D) depth,
      (∀ diary formation, codeReadout code (classicalAccessDensity S c J diary formation) = FiniteLaw.point diary) ∧
      code.1.val = Fintype.card D ∧
      multiGateCount code.2.1.val ≤ classicalGateBound (order:=order) c J ∧
      multiMeasurementRounds code.2.1.val ≤ 1 ∧ multiTCount code.2.1.val = 0 := by
  refine ⟨(originalClassicalWord S c J hs).length + 1,
    Nat.add_le_add_right (original_classical_word_bound S c J hs) 1,
    originalClassicalCode S c J hs, original_classical_code_return S c J hs, ?_⟩
  have hb := original_classical_code_bill S c J hs
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2⟩

end SixBirdsBH.Decoding.PartialCutClassicalCompiler

#print axioms SixBirdsBH.Decoding.PartialCutClassicalCompiler.prepared_kickback_eigen
#print axioms SixBirdsBH.Decoding.PartialCutClassicalCompiler.original_classical_word_intertwines
#print axioms SixBirdsBH.Decoding.PartialCutClassicalCompiler.original_classical_code_return
#print axioms SixBirdsBH.Decoding.PartialCutClassicalCompiler.original_classical_code_bill
#print axioms SixBirdsBH.Decoding.PartialCutClassicalCompiler.original_classical_native_compiler
