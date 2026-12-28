import SixBirdsBH.Recovery.PhysicalChannels

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]

theorem physical_unitary_swap (U : CMatrix P P) :
    relocate (Equiv.prodComm P R) (U ⊗ₖ (1 : CMatrix R R))=
      (1 : CMatrix R R) ⊗ₖ U := by
  ext ⟨r,p⟩ ⟨s,q⟩
  simp [relocate,Matrix.kronecker_apply,mul_comm]

def physicalSelectionChart (A : Finset P) : Basis P ≃
    (Basis (Selected A) × Basis (Unselected A)) where
  toFun p := ((fun a => p a.val),(fun b => p b.val))
  invFun p w := if hw : w∈A then p.1 ⟨w,hw⟩ else p.2 ⟨w,hw⟩
  left_inv p := by funext w; by_cases hw : w∈A <;> simp [hw]
  right_inv p := by
    apply Prod.ext
    · funext w; simp [w.property]
    · funext w; simp [w.property]

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z]

def diaryPreparationChannel (f : F → Bool) : KrausFamily (Basis D) (Basis (ClassicalWires D F Z)) Unit :=
  appendBasisFamily (sumBasisEquiv D (F ⊕ Z)) (flagWord (formationFlags (Z:=Z) f))

theorem diary_initial_chart_diagram :
    (Equiv.prodComm (Basis (ClassicalWires D F Z)) (Basis D)).trans
      (referenceTraceChart (Basis D) (sumBasisEquiv D (F ⊕ Z)))=initialDiaryChart := by
  apply Equiv.ext
  intro p
  rfl

/-- The preparation channel's Choi state is exactly the original Bell diary
with the original formation and spectator preparation, before any evolution. -/
theorem diaryPreparationChannel_choi (f : F → Bool) :
    ((diaryPreparationChannel (D:=D) (Z:=Z) f).withReference (Basis D)).apply (bellDensity (Basis D))=
      (quantumScheduleInitial (D:=D) (Z:=Z) f).reindex (Equiv.prodComm _ _) := by
  classical
  apply density_reindex_injective (referenceTraceChart (Basis D) (sumBasisEquiv D (F ⊕ Z)))
  rw [diaryPreparationChannel,appendBasisFamily_reference,density_reindex_trans,
    diary_initial_chart_diagram,initial_diary_factor]

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def conditionedPhysicalChannel (S : LegalSchedule order) (t : ℕ) (f : F → Bool) :
    KrausFamily (Basis D) (Basis (ClassicalWires D F Z)) (Unit × Unit) :=
  (diaryPreparationChannel f).comp (isometryFamily (S.cumulative t) (S.cumulative_isClifford t).1)

theorem conditionedPhysicalChannel_choi (S : LegalSchedule order) (t : ℕ) (f : F → Bool) :
    ((conditionedPhysicalChannel S t f).withReference (Basis D)).apply (bellDensity (Basis D))=
      (S.state (quantumScheduleInitial f) t).reindex (Equiv.prodComm _ _) := by
  rw [conditionedPhysicalChannel,KrausFamily.comp_reference_apply,diaryPreparationChannel_choi,
    isometryFamily_reference]
  unfold LegalSchedule.state
  rw [density_reindex_encode]
  apply density_ext
  simp only [Density.encode]
  rw [physical_unitary_swap]

def conditionedAccessChannel (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (f : F → Bool) :
    KrausFamily (Basis D) (Basis (Selected (accessSet (order:=order) c J)))
      ((Unit × Unit) × Basis (Unselected (accessSet (order:=order) c J))) :=
  (conditionedPhysicalChannel S c.val f).comp (traceFamily (physicalSelectionChart (accessSet (order:=order) c J)))

theorem physical_reference_selection_diagram (A : Finset (ClassicalWires D F Z)) :
    (Equiv.prodComm (Basis (ClassicalWires D F Z)) (Basis D)).trans
      (referenceTraceChart (Basis D) (physicalSelectionChart A))=referenceAccessChart A := by
  apply Equiv.ext
  intro p
  rfl

/-- The Choi state of the explicit prepare/evolve/discard channel equals the
original selected source, including all off-diagonal logical coherences. -/
theorem conditionedAccessChannel_choi (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (f : F → Bool) :
    ((conditionedAccessChannel S c J f).withReference (Basis D)).apply (bellDensity (Basis D))=
      conditionedReferenceAccess S c J f := by
  classical
  rw [conditionedAccessChannel,KrausFamily.comp_reference_apply,conditionedPhysicalChannel_choi,
    traceFamily_reference,density_reindex_trans,physical_reference_selection_diagram]
  rfl

/-- Full logical-input return: the response extracted from the actual Choi
blocks is the actual physical prepare/evolve/partial-trace channel on P. -/
theorem conditionedAccessChannel_response (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (f : F → Bool) (P : CMatrix (Basis D) _) :
    encodedOperator (conditionedReferenceAccess S c J f) P=
      krausMap (conditionedAccessChannel S c J f).op P := by
  rw [← conditionedAccessChannel_choi S c J f,← KrausFamily.encodedOperator_apply,encodedOperator_bell]

end SixBirdsBH.Recovery
