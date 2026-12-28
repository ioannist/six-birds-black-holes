import SixBirdsBH.Architecture.PredictiveQuotient
import SixBirdsBH.Access.PhaseCuts

noncomputable section
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access

def nativeCurrent (d : Bool) := (phaseSchedule.atCut (phaseInitial d) 2).marginalRight
def nativeRetained (d : Bool) := retainedPhysical phaseOrder phaseSchedule (phaseInitial d) 2
def nativeFuture (d : Bool) := terminalPhysicalRadiation phaseOrder phaseSchedule (phaseInitial d)

theorem native_current_equal : nativeCurrent false=nativeCurrent true :=
  density_reindex_injective phaseRadiationBasis original_phase_same_radiation

theorem native_future_ne : nativeFuture false≠nativeFuture true := by
  intro he
  apply original_phase_future_split
  exact congrArg (Density.reindex phasePhysicalChart) he

theorem native_retained_ne : nativeRetained false≠nativeRetained true := by
  intro he
  apply native_future_ne
  change terminalPhysicalRadiation phaseOrder phaseSchedule (phaseInitial false)=
    terminalPhysicalRadiation phaseOrder phaseSchedule (phaseInitial true)
  rw [terminal_from_retained phaseSchedule (phaseInitial false) 2 (by decide),
    terminal_from_retained phaseSchedule (phaseInitial true) 2 (by decide)]
  exact congrArg (advancePhysical phaseSchedule 2 (3-2)) he

/-- The retained carrier strictly refines actual current radiation, on one
fixed original schedule. This is not the earlier refuted spectral-H4 claim. -/
theorem native_retained_does_not_descend :
    ¬∃ f : Density (Basis (Radiation phaseOrder 2)) → Density (Basis PhaseWires),∀ d,
      f (nativeCurrent d)=nativeRetained d := by
  rintro ⟨f,hf⟩
  apply native_retained_ne
  rw [← hf false,← hf true,native_current_equal]

theorem native_retained_retains_current (d : Bool) :
    radiationOfPhysical phaseOrder 2 (nativeRetained d)=nativeCurrent d :=
  retained_current_return phaseOrder phaseSchedule (phaseInitial d) 2

theorem native_retained_predicts_future (d : Bool) :
    advancePhysical phaseSchedule 2 (3-2) (nativeRetained d)=nativeFuture d :=
  (terminal_from_retained phaseSchedule (phaseInitial d) 2 (by decide)).symm

theorem native_current_not_predictively_complete (cap : ℕ) :
    ¬∀ d e,nativeCurrent d=nativeCurrent e → TerminalLawEq cap phaseSchedule (phaseInitial d) (phaseInitial e) := by
  intro he
  apply native_retained_ne
  exact (terminal_laws_iff_retained cap phaseSchedule 2 (by decide) _ _).mp
    (he false true native_current_equal)

/-- Strictness is witnessed inside the actual bounded terminal code class,
not merely by different ambient matrices. This is law separation, not a
one-shot successful decoder asserted from density inequality alone. -/
theorem native_terminal_separating_code (cap : ℕ) :
    ∃ c : SixBirdsBH.Decoding.MultiCode PhaseWires Bool cap 2,
      SixBirdsBH.Decoding.codeReadout c (nativeFuture false)≠
        SixBirdsBH.Decoding.codeReadout c (nativeFuture true) := by
  classical
  by_contra! he
  apply native_retained_ne
  exact (terminal_laws_iff_retained cap phaseSchedule 2 (by decide) _ _).mp he

end SixBirdsBH.Architecture
