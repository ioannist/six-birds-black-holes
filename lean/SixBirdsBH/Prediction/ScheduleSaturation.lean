import SixBirdsBH.Evaporation.ScheduleTerminal
import SixBirdsBH.Prediction.Saturation

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Prediction
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

/-- All scalar hypotheses of saturation persistence are now derived from the
legal circuit and its moving density cuts. Only full initial purity is needed. -/
theorem schedule_saturated_persistent (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (hρ : HasPureKet ρ) {start t : ℕ}
    (hs : Saturated n (Fintype.card E) (S.entropy ρ) start)
    (hst : start ≤ t) (htn : t ≤ n) :
    Saturated n (Fintype.card E) (S.entropy ρ) t :=
  saturated_persistent hs (fun j hj => (S.entropy_step ρ hρ j hj).1) hst htn

theorem schedule_saturation_tail_mismatch (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (hρ : HasPureKet ρ) {start : ℕ}
    (hs : Saturated n (Fintype.card E) (S.entropy ρ) start) :
    ∀ t, start ≤ t → t < n →
      S.entropy ρ (t+1) ≠ min (S.entropy ρ t + 1) (n : ℝ) :=
  saturation_tail_mismatch hs (fun j hj => (S.entropy_step ρ hρ j hj).1)
    (S.entropy_le_radiation ρ) (S.entropy_le_complement ρ hρ)

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def classicalScheduleInitial (d : D → Bool) (f : F → Bool) :
    Density (Basis (ClassicalWires D F Z) × Basis (Fin 0)) :=
  (classicalConditioned d f).tensor (basisState (zeroWord (Fin 0)))

def quantumScheduleInitial (f : F → Bool) :
    Density (Basis (ClassicalWires D F Z) × Basis D) :=
  ((quantumConditioned f).reindex quantumPhysicalReferenceEquiv).reindex (Equiv.prodComm _ _)

theorem classicalScheduleInitial_pure (d : D → Bool) (f : F → Bool) :
    HasPureKet (classicalScheduleInitial (Z:=Z) d f) :=
  (classicalConditioned_hasPureKet d f).tensor (basisState_hasPureKet _)

theorem quantumScheduleInitial_pure (f : F → Bool) :
    HasPureKet (quantumScheduleInitial (D:=D) (Z:=Z) f) :=
  ((quantumConditioned_hasPureKet f).reindex quantumPhysicalReferenceEquiv).reindex _

variable {order' : ClassicalWires D F Z ≃ Fin n}

theorem classical_schedule_terminal (S : LegalSchedule order') (d : D → Bool) (f : F → Bool) :
    S.entropy (classicalScheduleInitial d f) n = 0 := by
  rw [S.entropy_terminal, classicalScheduleInitial, density_tensor_marginal]
  exact (classicalConditioned_hasPureKet d f).entropy_zero

theorem quantum_schedule_terminal (S : LegalSchedule order') (f : F → Bool) :
    S.entropy (quantumScheduleInitial f) n = Fintype.card D := by
  rw [S.entropy_terminal]
  have h := quantumConditioned_full_physical_entropy (D:=D) (Z:=Z) f
    (1 : CMatrix (Basis (ClassicalWires D F Z)) _) (by simp [IsEncoding])
  rw [interiorEvolution_physical_marginal, density_encode_identity] at h
  exact h

/-- Classical saturation occurs at an emission time for every n>0, with no
scrambling, supplied entropy step or endpoint hypothesis. -/
theorem classical_schedule_saturation (S : LegalSchedule order') (hn : 0 < n)
    (d : D → Bool) (f : F → Bool) :
    ∃ start, start < n ∧ Saturated n 0 (S.entropy (classicalScheduleInitial d f)) start ∧
      (∀ t, t < start → ¬Saturated n 0 (S.entropy (classicalScheduleInitial d f)) t) ∧
      ∀ t, start ≤ t → t < n →
        S.entropy (classicalScheduleInitial d f) (t+1) ≠
          min (S.entropy (classicalScheduleInitial d f) t + 1) (n : ℝ) := by
  classical
  have hex := classical_saturation_exists hn
    (S.entropy_nonneg (classicalScheduleInitial d f) (n-1))
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex,hs.1,hs.2,?_,?_⟩
  · intro t ht hsat
    exact Nat.find_min hex ht ⟨by omega,hsat⟩
  · exact schedule_saturation_tail_mismatch S _ (classicalScheduleInitial_pure d f) hs.2

/-- The conditioned quantum shift is m, with terminal saturation permitted.
In particular the n=m=1 post-saturation emission interval may be empty. -/
theorem quantum_schedule_saturation (S : LegalSchedule order') (f : F → Bool) :
    ∃ start, start ≤ n ∧
      Saturated n (Fintype.card D) (S.entropy (quantumScheduleInitial f)) start ∧
      (∀ t, t < start → ¬Saturated n (Fintype.card D) (S.entropy (quantumScheduleInitial f)) t) ∧
      ∀ t, start ≤ t → t < n →
        S.entropy (quantumScheduleInitial f) (t+1) ≠
          min (S.entropy (quantumScheduleInitial f) t + 1) (n : ℝ) := by
  classical
  have hex := quantum_saturation_exists (quantum_schedule_terminal S f)
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex,hs.1,hs.2,?_,?_⟩
  · intro t ht hsat
    exact Nat.find_min hex ht ⟨by omega,hsat⟩
  · exact schedule_saturation_tail_mismatch S _ (quantumScheduleInitial_pure f) hs.2

end SixBirdsBH.Prediction
