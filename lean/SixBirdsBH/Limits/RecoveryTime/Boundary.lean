import SixBirdsBH.Limits.RecoveryTime.Time
import SixBirdsBH.Recovery.CoherentInitial

/-! UNCHECKED. Existing genuine minima at clock0/terminal, with empty diary
and physical-size0 handled as actual source boundaries, never by sampling. -/
noncomputable section
namespace SixBirdsBH.Limits.RecoveryTime
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {N : ℕ} {order : ClassicalWires D F Z≃Fin N}

theorem classical_time_zero_iff (S : LegalSchedule order) :
    descriptiveCollapseTime S=0 ↔ Fintype.card D=0 := by
  have h := (descriptiveBudget_zero_iff_after_collapse S (0 : EvaporationClock N)).symm
  simp only [Fin.val_zero,descriptiveBudget_initial] at h
  constructor
  · intro hz; exact h.mp (by omega)
  · intro hz; have := h.mpr hz; omega

theorem quantum_time_zero_iff (S : LegalSchedule order) :
    coherentCollapseTime S=0 ↔ Fintype.card D=0 := by
  have h := (coherentBudget_zero_iff_after_collapse S (0 : EvaporationClock N)).symm
  simp only [Fin.val_zero,coherentBudget_initial] at h
  constructor
  · intro hz; exact h.mp (by omega)
  · intro hz; have := h.mpr hz; omega

theorem nonempty_diary_positive_times (S : LegalSchedule order) (d : D) :
    0<descriptiveCollapseTime S ∧ 0<operationalCollapseTime S ∧ 0<coherentCollapseTime S := by
  letI : Nonempty D := ⟨d⟩
  have hn : Fintype.card D≠0 := Fintype.card_ne_zero (α:=D)
  have hd : descriptiveCollapseTime S≠0 := fun h=>hn ((classical_time_zero_iff S).mp h)
  have hq : coherentCollapseTime S≠0 := fun h=>hn ((quantum_time_zero_iff S).mp h)
  exact ⟨Nat.pos_of_ne_zero hd,by rw [←classical_collapse_times_equal];exact Nat.pos_of_ne_zero hd,
    Nat.pos_of_ne_zero hq⟩

theorem empty_diary_times [IsEmpty D] (S : LegalSchedule order) :
    descriptiveCollapseTime S=0 ∧ operationalCollapseTime S=0 ∧ coherentCollapseTime S=0 := by
  have hd := (classical_time_zero_iff S).mpr (Fintype.card_eq_zero)
  have hq := (quantum_time_zero_iff S).mpr (Fintype.card_eq_zero)
  exact ⟨hd,by rw [←classical_collapse_times_equal];exact hd,hq⟩

theorem zero_physical_times (order0 : ClassicalWires D F Z≃Fin 0) (S : LegalSchedule order0) :
    descriptiveCollapseTime S=0 ∧ operationalCollapseTime S=0 ∧ coherentCollapseTime S=0 := by
  letI : IsEmpty D := ⟨fun d=>Fin.elim0 (order0 (.inl d))⟩
  exact empty_diary_times S

theorem actual_terminal_clipping (S : LegalSchedule order) :
    ¬N<descriptiveCollapseTime S ∧ ¬N<operationalCollapseTime S ∧ ¬N<coherentCollapseTime S := by
  exact ⟨Nat.not_lt_of_ge (descriptiveCollapseTime_bound S),
    by rw [←classical_collapse_times_equal];exact Nat.not_lt_of_ge (descriptiveCollapseTime_bound S),
    Nat.not_lt_of_ge (coherentCollapseTime_bound S)⟩

#print axioms classical_time_zero_iff
#print axioms quantum_time_zero_iff
#print axioms nonempty_diary_positive_times
#print axioms empty_diary_times
#print axioms zero_physical_times
#print axioms actual_terminal_clipping
end SixBirdsBH.Limits.RecoveryTime
