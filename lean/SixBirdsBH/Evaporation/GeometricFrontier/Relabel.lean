import SixBirdsBH.Evaporation.ScheduleWireBridge

noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E]

def holeNumeric (e : P ≃ Fin n) (t : ℕ) : Hole e t ≃ Hole (Equiv.refl (Fin n)) t where
  toFun q := ⟨e q.val,q.property⟩
  invFun q := ⟨e.symm q.val,by simpa using q.property⟩
  left_inv q := by apply Subtype.ext; exact e.symm_apply_apply q.val
  right_inv q := by apply Subtype.ext; exact e.apply_symm_apply q.val

/-- Pull an ACTUAL numeric legal schedule to the original tagged physical wires. -/
def pullNumericSchedule (e : P ≃ Fin n) (S : LegalSchedule (Equiv.refl (Fin n))) : LegalSchedule e where
  word t := (S.word t).map (CliffordGate.map (holeNumeric e t.val).symm.toEmbedding)

theorem pull_compiledStep (e : P ≃ Fin n) (S : LegalSchedule (Equiv.refl (Fin n))) (t : Fin n) :
    (pullNumericSchedule e S).compiledStep t =
      (S.compiledStep t).map (CliffordGate.map e.symm.toEmbedding) := by
  unfold LegalSchedule.compiledStep pullNumericSchedule
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

theorem pull_compiled (e : P ≃ Fin n) (S : LegalSchedule (Equiv.refl (Fin n))) (t : ℕ) :
    (pullNumericSchedule e S).compiled t = (S.compiled t).map (CliffordGate.map e.symm.toEmbedding) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [LegalSchedule.compiled]
    split
    · rw [ih,pull_compiledStep,List.map_append]
    · exact ih

theorem pull_cumulative (e : P ≃ Fin n) (S : LegalSchedule (Equiv.refl (Fin n))) (t : ℕ) :
    relocate (wireBasisEquiv e) ((pullNumericSchedule e S).cumulative t) = S.cumulative t := by
  rw [← LegalSchedule.compiled_matrix,pull_compiled,cliffordWord_map_equiv,S.compiled_matrix]
  change relocate (wireBasisEquiv e) (relocate (wireBasisEquiv e).symm (S.cumulative t)) = _
  exact relocate_inverse _ _

theorem pull_environment_operator (e : P ≃ Fin n) (S : LegalSchedule (Equiv.refl (Fin n))) (t : ℕ) :
    relocate (Equiv.prodCongr (wireBasisEquiv e) (Equiv.refl (Basis E)))
      ((pullNumericSchedule e S).cumulative t ⊗ₖ (1 : CMatrix (Basis E) _)) =
        S.cumulative t ⊗ₖ (1 : CMatrix (Basis E) _) := by
  ext ⟨p,r⟩ ⟨q,s⟩
  have h := congrArg (fun M => M p q) (pull_cumulative e S t)
  change (pullNumericSchedule e S).cumulative t ((wireBasisEquiv e).symm p)
      ((wireBasisEquiv e).symm q) * (1 : CMatrix (Basis E) _) r s = _
  change (pullNumericSchedule e S).cumulative t ((wireBasisEquiv e).symm p)
      ((wireBasisEquiv e).symm q) = _ at h
  rw [h]
  rfl

/-- Full arbitrary correlated state transport, with E fixed at operator level. -/
theorem pull_state (e : P ≃ Fin n) (S : LegalSchedule (Equiv.refl (Fin n)))
    (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    ((pullNumericSchedule e S).state ρ t).reindex
      (Equiv.prodCongr (wireBasisEquiv e) (Equiv.refl (Basis E))) =
    S.state (ρ.reindex (Equiv.prodCongr (wireBasisEquiv e) (Equiv.refl (Basis E)))) t := by
  unfold LegalSchedule.state
  rw [density_reindex_encode]
  apply density_ext
  change relocate _ _ * _ * (relocate _ _)ᴴ = _
  rw [pull_environment_operator]
  rfl

#print axioms pull_compiledStep
#print axioms pull_compiled
#print axioms pull_cumulative
#print axioms pull_environment_operator
#print axioms pull_state
end SixBirdsBH.Evaporation.GeometricFrontier
