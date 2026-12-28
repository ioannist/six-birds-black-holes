import SixBirdsBH.Horizon.NativeSchedule

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.SoftHair.Receipts
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Horizon SixBirdsBH.Architecture

abbrev Program := List Bool
abbrev Wires := Bool ⊕ Unit

def sector : Bool → Unit := fun _ => ()

/-- Explicit externally supplied executable copy plan. -/
def registeredCode : Program := [false,true]

inductive Request where
  | copySector
  deriving DecidableEq, Repr

/-- Actual finite compiler from the independently given request. -/
def compileRequest : Request → Program
  | .copySector => [false,true]

/-- Native realization uses only named CX gates, uniform over the unknown h. -/
def realize (p : Program) : List (CliffordGate Wires) := p.map (copyGate sector)

def installedWord : List (CliffordGate Wires) := realize registeredCode

theorem actual_compiler_returns_registered_code : compileRequest .copySector=registeredCode := rfl

theorem installed_width : Fintype.card Wires=3 := by norm_num [Wires]
theorem installed_gate_count : installedWord.length=2 := rfl

theorem native_word_return (h : Bool) :
    (basisState (sourceBit (S:=Unit) h)).encode (cliffordCircuitMatrix installedWord)
      (cliffordCircuit_isClifford _).1=basisState (preparedBit sector h) := by
  apply copy_list_selected sector h [false,true]
  · decide
  · cases h <;> simp

def formationSchedule : LegalSchedule (sectorEmissionOrder (K:=Bool) (S:=Unit)) :=
  firstSchedule sectorEmissionOrder installedWord

theorem formation_cumulative_return : formationSchedule.cumulative 1=cliffordCircuitMatrix installedWord := by
  rw [← LegalSchedule.compiled_matrix]
  exact congrArg cliffordCircuitMatrix
    (first_schedule_compiled_positive sectorEmissionOrder installedWord (by norm_num) 1 (by omega))

/-- A genuine original legal formation followed by one sector-wire emission. -/
theorem formation_physical_return (h : Bool) :
    retainedPhysical sectorEmissionOrder formationSchedule (sectorInitial (S:=Unit) h) 1=
      basisState (preparedBit sector h) := by
  unfold retainedPhysical sectorInitial
  rw [LegalSchedule.state_physical_marginal,density_tensor_marginal]
  apply density_ext
  change formationSchedule.cumulative 1*(basisState (sourceBit (S:=Unit) h)).matrix*
    (formationSchedule.cumulative 1)ᴴ=(basisState (preparedBit sector h)).matrix
  rw [formation_cumulative_return]
  exact congrArg Density.matrix (native_word_return h)

def formationCurrent (h : Bool) : Density (Basis Unit) :=
  ((formationSchedule.atCut (sectorInitial (S:=Unit) h) 1).marginalRight).reindex
    (wireBasisEquiv sectorRadiationWire)

/-- The entire actual emitted radiation, not just a capability label. -/
theorem formation_current_return (h : Bool) : formationCurrent h=basisState (oneHotBasis ()) := by
  unfold formationCurrent
  rw [← retained_current_return sectorEmissionOrder formationSchedule
    (sectorInitial (S:=Unit) h) 1,formation_physical_return]
  unfold radiationOfPhysical
  rw [basisState_reindex]
  change ((basisState
    ((fun p : Radiation sectorEmissionOrder 1 => preparedBit sector h p.val),
      (fun p : Hole sectorEmissionOrder 1 => preparedBit sector h p.val))).marginalRight).reindex
      (wireBasisEquiv sectorRadiationWire)=_
  rw [← basisState_tensor,density_tensor_marginal,basisState_reindex]
  congr 1

theorem formation_future_separates (cap : ℕ) (h j : Bool) :
    TerminalLawEq cap formationSchedule (sectorInitial (S:=Unit) h) (sectorInitial (S:=Unit) j) ↔ h=j := by
  rw [terminal_laws_iff_retained cap formationSchedule 1 (by norm_num),formation_physical_return,formation_physical_return]
  constructor
  · intro he
    have hb := basisState_injective he
    by_contra hn
    have hh := congrFun hb (.inl h)
    simp [preparedBit,hn] at hh
  · rintro rfl
    rfl

end SixBirdsBH.SoftHair.Receipts
