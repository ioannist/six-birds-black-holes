import SixBirdsBH.Evaporation.ScheduleTerminal

noncomputable section
namespace SixBirdsBH.Evaporation
open SixBirdsQGGR SixBirdsBH.Information

abbrev EvaporationClock (n : ℕ) := Fin (n+1)

def terminalClock (n : ℕ) : EvaporationClock n := ⟨n,by omega⟩

def nextClock {n : ℕ} (t : EvaporationClock n) : EvaporationClock n :=
  ⟨min (t.val+1) n,by omega⟩

theorem nextClock_terminal (n : ℕ) : nextClock (terminalClock n) = terminalClock n := by
  apply Fin.ext
  dsimp [nextClock,terminalClock]
  omega

theorem nextClock_emission {n : ℕ} (t : EvaporationClock n) (ht : t.val < n) :
    (nextClock t).val = t.val+1 := by dsimp [nextClock]; omega

/-- Fixed schedule and catalog label give a genuine finite absorbing microhost.
The dynamics schedule is not hidden inside the label by this construction. -/
def scheduleMicroNext {n : ℕ} {L : Type*} (h : EvaporationClock n × L) :
    EvaporationClock n × L := (nextClock h.1,h.2)

theorem scheduleMicroNext_terminal {n : ℕ} {L : Type*} (label : L) :
    scheduleMicroNext (terminalClock n,label) = (terminalClock n,label) := by
  simp [scheduleMicroNext,nextClock_terminal]

def scheduleMicroKernel {n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (h : EvaporationClock n × L) : FiniteLaw (EvaporationClock n × L) :=
  FiniteLaw.point (scheduleMicroNext h)

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

/-- The finite host is observed through the actual cumulative circuit density. -/
def scheduleMicroEntropy {L : Type*} (S : LegalSchedule order)
    (initial : L → Density (Basis P × Basis E)) (h : EvaporationClock n × L) : ℝ :=
  S.entropy (initial h.2) h.1.val

theorem scheduleMicroEntropy_terminal {L : Type*} (S : LegalSchedule order)
    (initial : L → Density (Basis P × Basis E)) (label : L) :
    scheduleMicroEntropy S initial (scheduleMicroNext (terminalClock n,label)) =
      renyiTwoBits (initial label).marginalRight := by
  rw [scheduleMicroNext_terminal]
  exact S.entropy_terminal _

end SixBirdsBH.Evaporation
