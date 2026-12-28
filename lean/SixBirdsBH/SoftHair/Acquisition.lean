import SixBirdsBH.SoftHair.ReceiptNative
import BeforeBirds.Prices
import BeforeBirds.Sources

noncomputable section
namespace SixBirdsBH.SoftHair.Receipts
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access SixBirdsBH.Horizon
open BeforeBirds

inductive Command where
  | fetch (provided : Program)
  | rentApparatus
  | observe
  | compile (request : Request)
  | audit
  | maintain
  | install
  deriving Repr, DecidableEq

/-- Per-command historical booking policy, not a physical energy law.
The installed-interface coordinate is the actual three-wire width. -/
def tariff : Command → PriceProfile
  | .fetch _ => { sourceAccess := 1 }
  | .rentApparatus => { apparatusCost := 1 }
  | .observe => { observerCost := 1 }
  | .compile _ => { computation := 1 }
  | .audit => { auditCost := 1 }
  | .maintain => { maintenance := 1 }
  | .install => { interfaceCost := Fintype.card Wires }

structure AcquisitionState where
  buffer : Option Program := none
  checked : Bool := false
  installed : Option Program := none
  external : Bool := false
  apparatusReady : Bool := false
  maintained : Bool := false
  price : PriceProfile := PriceProfile.zero
  history : List Command := []
  deriving DecidableEq

/-- Executable acquisition work, before the independently declared tariff.
A code audit checks the literal compiled program, whose native semantics are
proved in Native.lean. Neither route inspects the unknown state label h. -/
def coreStep (st : AcquisitionState) : Command → Option AcquisitionState
  | .fetch p => some {st with buffer:=some p,checked:=false,external:=true}
  | .rentApparatus => some {st with apparatusReady:=true}
  | .compile req => some {st with buffer:=some (compileRequest req),checked:=false,external:=false}
  | .observe =>
    if st.external && st.apparatusReady then
      match st.buffer with
      | none => none
      | some p => if p=registeredCode then some {st with checked:=true} else none
    else none
  | .audit =>
    if !st.external then
      match st.buffer with
      | none => none
      | some p => if p=registeredCode then some {st with checked:=true} else none
    else none
  | .maintain => some {st with maintained:=true}
  | .install =>
    if st.checked && (st.external || st.maintained) then
      match st.buffer with
      | none => none
      | some p => some {st with installed:=some p}
    else none

/-- A successful operation books its actual command cost and appends its event.
Insufficient declared token budget rejects the operation. -/
def acquisitionStep (budget : Nat) (st : AcquisitionState) (op : Command) : Option AcquisitionState := do
  let nxt ← coreStep st op
  let price := PriceProfile.add st.price (tariff op)
  if price.simpleTotal ≤ budget then
    some {nxt with price:=price,history:=st.history++[op]}
  else none

def acquire (budget : Nat) : AcquisitionState → List Command → Option AcquisitionState
  | st,[] => some st
  | st,op::ops => (acquisitionStep budget st op).bind (fun nxt => acquire budget nxt ops)

def initial : AcquisitionState := {}

def externalCommands : List Command :=
  [.fetch registeredCode,.rentApparatus,.observe,.install]

def internalCommands : List Command :=
  [.compile .copySector,.audit,.maintain,.install]

def externalPrice : PriceProfile :=
  {sourceAccess:=1,interfaceCost:=3,apparatusCost:=1,observerCost:=1}

def internalPrice : PriceProfile :=
  {interfaceCost:=3,computation:=1,auditCost:=1,maintenance:=1}

def externalState : AcquisitionState :=
  {buffer:=some registeredCode,checked:=true,installed:=some registeredCode,
   external:=true,apparatusReady:=true,price:=externalPrice,history:=externalCommands}

def internalState : AcquisitionState :=
  {buffer:=some registeredCode,checked:=true,installed:=some registeredCode,
   maintained:=true,price:=internalPrice,history:=internalCommands}

/-- Kernel computation of both procedures, not assumed successful-run fields. -/
theorem actual_acquisition_runs :
    acquire 6 initial externalCommands=some externalState ∧
    acquire 6 initial internalCommands=some internalState := by decide

/-- Price equality in one coordinate/scalar does not identify resource histories. -/
theorem derived_price_collision :
    externalState.price.interfaceCost=internalState.price.interfaceCost ∧
    externalState.price.simpleTotal=6 ∧ internalState.price.simpleTotal=6 ∧
    PriceProfile.Incomparable externalState.price internalState.price := by decide

theorem acquisition_prefix_append (budget : Nat) (st nxt : AcquisitionState) (op : Command)
    (h : acquisitionStep budget st op=some nxt) :
    nxt.history=st.history++[op] ∧ nxt.price=PriceProfile.add st.price (tariff op) := by
  unfold acquisitionStep at h
  cases hc : coreStep st op with
  | none => simp [hc] at h
  | some after =>
    simp only [hc,Option.bind_some] at h
    split at h
    · cases h
      exact ⟨rfl,rfl⟩
    · contradiction

/-- Literal traces of every prefix's historical price, including zero. -/
def prefixPrices (ops : List Command) : List (Option PriceProfile) :=
  ((List.range (ops.length+1)).map fun n => (acquire 6 initial (ops.take n)).map AcquisitionState.price)

theorem actual_price_transition_traces :
    prefixPrices externalCommands=[some PriceProfile.zero,
      some {sourceAccess:=1},some {sourceAccess:=1,apparatusCost:=1},
      some {sourceAccess:=1,apparatusCost:=1,observerCost:=1},some externalPrice] ∧
    prefixPrices internalCommands=[some PriceProfile.zero,
      some {computation:=1},some {computation:=1,auditCost:=1},
      some {computation:=1,auditCost:=1,maintenance:=1},some internalPrice] := by decide

/-- Source origin is extracted from executed acquisition commands. -/
def sourceKinds (ops : List Command) : List SourceKind := ops.filterMap fun op =>
  match op with
  | .fetch _ => some .external
  | .compile _ => some .generated
  | _ => none

theorem actual_source_difference :
    sourceKinds externalState.history=[.external] ∧
    sourceKinds internalState.history=[.generated] := by decide

/-- Failed gates prevent installation: no audit, incomplete source, or no budget. -/
theorem acquisition_failure_controls :
    acquire 6 initial [.install]=none ∧
    acquire 6 initial [.compile .copySector,.install]=none ∧
    acquire 6 initial [.fetch [false],.rentApparatus,.observe,.install]=none ∧
    acquire 0 initial externalCommands=none ∧ acquire 0 initial internalCommands=none := by decide

def routeCommands (external : Bool) : List Command := if external then externalCommands else internalCommands

def acquiredProgram (external : Bool) : Option Program :=
  (acquire 6 initial (routeCommands external)).bind AcquisitionState.installed

theorem actual_installed_program (external : Bool) : acquiredProgram external=some registeredCode := by
  cases external
  · simp [acquiredProgram,routeCommands,actual_acquisition_runs.2,internalState]
  · simp [acquiredProgram,routeCommands,actual_acquisition_runs.1,externalState]

/-- Moving-cut emitted-radiation view of the program ACTUALLY installed by the
acquisition procedure, not a current label appended independently to a receipt. -/
def acquiredCurrent (external : Bool) (h : Bool) :=
  (acquiredProgram external).map fun p =>
    (((firstSchedule sectorEmissionOrder (realize p)).atCut (sectorInitial (S:=Unit) h) 1).marginalRight).reindex
      (wireBasisEquiv sectorRadiationWire)

theorem actual_acquired_current_return (external h : Bool) :
    acquiredCurrent external h=some (basisState (oneHotBasis ())) := by
  unfold acquiredCurrent
  rw [actual_installed_program]
  change some (formationCurrent h)=_
  rw [formation_current_return]

end SixBirdsBH.SoftHair.Receipts
