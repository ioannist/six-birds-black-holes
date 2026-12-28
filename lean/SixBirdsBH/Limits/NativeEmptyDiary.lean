import SixBirdsBH.Limits.NativeTimeReturn

/-! The actual empty-diary boundary for arbitrary native schedules. The
readout is constant and the reference Hilbert space has dimension one.
No good event, Clifford property, flatness, or source probability is used. -/

noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Limits.NativeEmptyDiary
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [IsEmpty D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- One certain output, since the actual diary-flag type is a singleton.
The optional failure outcome is a zero effect on the whole input carrier. -/
def emptyDiaryPOVM {I : Type*} [Fintype I] [DecidableEq I] :
    FinitePOVM I (Option (D → Bool)) where
  effect
    | none => 0
    | some _ => 1
  positive o := by
    cases o with
    | none => exact Matrix.PosSemidef.zero
    | some _ => exact Matrix.PosSemidef.one
  complete := by
    rw [Fintype.sum_option]
    simp only [zero_add, Fintype.sum_unique]

theorem emptyDiaryPOVM_probability {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (d : D → Bool) :
    outcomeProbability (emptyDiaryPOVM (D:=D)) (some d) ρ = 1 := by
  simp [outcomeProbability, emptyDiaryPOVM, Matrix.one_mul, ρ.trace_one]

/-- A one-dimensional reference decouples from every complement on every
actual density. In particular E_F need not be removed or made accessible. -/
theorem empty_reference_decoupled {A C : Type*} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] (ρ : Density (Basis D × (A × C))) : Decoupled ρ := by
  let σ := ((complementJoint ρ).reindex (Equiv.prodComm (Basis D) C)).marginalRight
  refine ⟨σ, ?_⟩
  apply density_ext
  ext ⟨r,c⟩ ⟨s,d⟩
  have hrs : s=r := Subsingleton.elim _ _
  subst s
  change (complementJoint ρ).matrix (r,c) (r,d) =
    (maximallyMixed (Basis D)).matrix r r *
      ∑ t : Basis D, (complementJoint ρ).matrix (t,c) (t,d)
  have hr : r=(default : Basis D) := Subsingleton.elim _ _
  simp [maximallyMixed, Matrix.diagonal_apply, Fintype.card_unique, hr]
  exact congrArg₂ (fun (u v : Basis D) => (complementJoint ρ).matrix (u,c) (v,d))
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

theorem empty_descriptive (S : NativeSchedule order) (c : EvaporationClock (n+1))
    (J : Finset (ClassicalWires D F Z)) : NativeBudgetReturn.Descriptive S c J := by
  intro _ _ _
  exact Subsingleton.elim _ _

theorem empty_classical (S : NativeSchedule order) (c : EvaporationClock (n+1))
    (J : Finset (ClassicalWires D F Z)) : NativeBudgetReturn.Classical S c J := by
  refine ⟨emptyDiaryPOVM (D:=D), ?_⟩
  intro l d
  rw [emptyDiaryPOVM_probability, if_pos (Subsingleton.elim l.1 d)]

theorem empty_coherent (S : NativeSchedule order) (c : EvaporationClock (n+1))
    (J : Finset (ClassicalWires D F Z)) : NativeBudgetReturn.Coherent S c J :=
  empty_reference_decoupled _

theorem empty_descriptiveBudget (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    NativeBudgetReturn.descriptiveBudget S c = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
  exact ⟨∅, (by simp [LegalInterior]), rfl, empty_descriptive S c ∅⟩

theorem empty_classicalBudget (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    NativeBudgetReturn.classicalBudget S c = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
  exact ⟨∅, (by simp [LegalInterior]), rfl, empty_classical S c ∅⟩

theorem empty_coherentBudget (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    NativeBudgetReturn.coherentBudget S c = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
  exact ⟨∅, (by simp [LegalInterior]), rfl, empty_coherent S c ∅⟩

theorem empty_budget_profile (S : NativeSchedule order) (c : EvaporationClock (n+1)) :
    NativeBudgetReturn.descriptiveBudget S c=0 ∧
    NativeBudgetReturn.classicalBudget S c=0 ∧
    NativeBudgetReturn.coherentBudget S c=0 :=
  ⟨empty_descriptiveBudget S c, empty_classicalBudget S c, empty_coherentBudget S c⟩

theorem empty_descriptiveCollapse (S : NativeSchedule order) :
    NativeTimeReturn.descriptiveCollapse S = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact NativeTimeReturn.firstZero_le _ _ (0 : EvaporationClock (n+1))
    (empty_descriptiveBudget S 0)

theorem empty_classicalCollapse (S : NativeSchedule order) :
    NativeTimeReturn.classicalCollapse S = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact NativeTimeReturn.firstZero_le _ _ (0 : EvaporationClock (n+1))
    (empty_classicalBudget S 0)

theorem empty_coherentCollapse (S : NativeSchedule order) :
    NativeTimeReturn.coherentCollapse S = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact NativeTimeReturn.firstZero_le _ _ (0 : EvaporationClock (n+1))
    (empty_coherentBudget S 0)

theorem empty_collapse_times (S : NativeSchedule order) :
    NativeTimeReturn.descriptiveCollapse S=0 ∧
    NativeTimeReturn.classicalCollapse S=0 ∧
    NativeTimeReturn.coherentCollapse S=0 :=
  ⟨empty_descriptiveCollapse S, empty_classicalCollapse S, empty_coherentCollapse S⟩

#print axioms emptyDiaryPOVM
#print axioms emptyDiaryPOVM_probability
#print axioms empty_reference_decoupled
#print axioms empty_descriptive
#print axioms empty_classical
#print axioms empty_coherent
#print axioms empty_descriptiveBudget
#print axioms empty_classicalBudget
#print axioms empty_coherentBudget
#print axioms empty_budget_profile
#print axioms empty_descriptiveCollapse
#print axioms empty_classicalCollapse
#print axioms empty_coherentCollapse
#print axioms empty_collapse_times

end SixBirdsBH.Limits.NativeEmptyDiary
