import SixBirdsBH.Closure.TemporalProgram
import SixBirdsBH.Architecture.SelectiveTomography.Joint

/-! Actual known-schedule/native/declared-infaller embedding on the full
physical register. The ancillary pool is prepared in its actual zero basis
state and discarded only at the declared end. Full chronological records and
all private Kraus indices remain separate. External reference/formation wires
are identity spectators, including their off-diagonal correlated blocks.
Infaller instruments and supports are fixed physical input data, never fields
asserting success, saturation, source applicability or a desired target. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.TemporalSource

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Architecture.SelectiveTomography
open SixBirdsBH.Closure.TemporalProgram
attribute [local instance] Classical.propDecidable

variable {P : Type} {n : ℕ} [Fintype P] [DecidableEq P]

/-- Actual pool of a fresh qubits; a=0 is handled by the same earned
zero-dimensional tensor chart, with no padded-source equivalence premise. -/
abbrev Physical (P : Type) (a : ℕ) := Basis (P ⊕ Fin a)

def prepare (a : ℕ) : KrausFamily (Basis P) (Physical P a) Unit :=
  appendBasisFamily (sumBasisEquiv P (Fin a)) (zeroWord (Fin a))

def discard (a : ℕ) : KrausFamily (Physical P a) (Basis P) (Basis (Fin a)) :=
  traceFamily (sumBasisEquiv P (Fin a))

theorem prepare_reference {R : Type} [Fintype R] [DecidableEq R]
    (a : ℕ) (rho : Density (R × Basis P)) :
    (((prepare a).withReference R).apply rho).reindex
      (referenceTraceChart R (sumBasisEquiv P (Fin a))) = rho.tensor (basisState (zeroWord (Fin a))) :=
  appendBasisFamily_reference _ _ _

theorem discard_reference {R : Type} [Fintype R] [DecidableEq R]
    (a : ℕ) (rho : Density (R × Physical P a)) :
    ((discard a).withReference R).apply rho =
      (rho.reindex (referenceTraceChart R (sumBasisEquiv P (Fin a)))).marginalRight :=
  traceFamily_reference _ _

/-- Native instructions act on actual emitted wires plus the fresh pool.
The other factor consists of the actual remaining physical Hole. -/
def nativeCut (order : P ≃ Fin n) (a t : ℕ) :
    (P ⊕ Fin a) ≃ ((Radiation order t ⊕ Fin a) ⊕ Hole order t) :=
  (((Equiv.sumCongr (physicalCut order t) (Equiv.refl (Fin a))).trans
    (Equiv.sumAssoc _ _ _)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))).trans
      (Equiv.sumAssoc _ _ _).symm

def nativeChart (order : P ≃ Fin n) (a t : ℕ) :
    Physical P a ≃ (Basis (Hole order t) × Basis (Radiation order t ⊕ Fin a)) :=
  (cutBasisEquiv (nativeCut order a t)).trans (Equiv.prodComm _ _)

def nativeInstrument (order : P ≃ Fin n) (a t : ℕ)
    (i : MultiInstruction (Radiation order t ⊕ Fin a)) :
    Instrument (Physical P a) (Physical P a) i.Outcome Unit :=
  chartInstrument (nativeChart order a t).symm (i.instrument.withReference (Basis (Hole order t)))

theorem native_operator (order : P ≃ Fin n) (a t : ℕ)
    (i : MultiInstruction (Radiation order t ⊕ Fin a)) (h : i.Outcome) :
    relocate (nativeChart order a t) ((nativeInstrument order a t i).op h ()) =
      (1 : CMatrix (Basis (Hole order t)) _) ⊗ₖ i.instrument.op h () :=
  relocate_inverse _ _

/-- Lift an actual physical-P instrument while leaving every ancillary
wire untouched. The chart is an explicit physical basis equivalence. -/
def physicalExtension (a : ℕ) {Ω K : Type} [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (M : Instrument (Basis P) (Basis P) Ω K) :
    Instrument (Physical P a) (Physical P a) Ω K :=
  chartInstrument ((sumBasisEquiv P (Fin a)).trans (Equiv.prodComm _ _)).symm
    (M.withReference (Basis (Fin a)))

theorem physicalExtension_operator (a : ℕ) {Ω K : Type}
    [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (M : Instrument (Basis P) (Basis P) Ω K) (h : Ω) (k : K) :
    relocate (sumBasisEquiv P (Fin a)) ((physicalExtension a M).op h k) =
      M.op h k ⊗ₖ (1 : CMatrix (Basis (Fin a)) _) := by
  ext ⟨p,u⟩ ⟨q,v⟩
  simp [physicalExtension,chartInstrument,Instrument.withReference,relocate,Matrix.kronecker_apply]
  ring

/-- An infaller primitive's declared physical support may contain radiation
and Hole wires together. Only its actual complement is an identity factor;
no arbitrary primitive is assigned an exterior-native gate cost. -/
def localPhysicalInstrument (A : Finset P) {Ω K : Type}
    [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (M : Instrument (Basis (Selected A)) (Basis (Selected A)) Ω K) :
    Instrument (Basis P) (Basis P) Ω K :=
  chartInstrument ((outputChart A).trans (Equiv.prodComm _ _)).symm
    (M.withReference (Basis (Unselected A)))

theorem localPhysical_operator (A : Finset P) {Ω K : Type}
    [Fintype Ω] [DecidableEq Ω] [Fintype K]
    (M : Instrument (Basis (Selected A)) (Basis (Selected A)) Ω K) (h : Ω) (k : K) :
    relocate ((outputChart A).trans (Equiv.prodComm _ _))
      ((localPhysicalInstrument A M).op h k) =
      (1 : CMatrix (Basis (Unselected A)) _) ⊗ₖ M.op h k :=
  relocate_inverse _ _

variable {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type}
  [∀ t, Fintype (F t)]
  (Ω K : Sigma F → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

def Outcome : Action order a F → Type
  | .inl _ => PUnit
  | .inr (.inl ⟨_,i⟩) => i.Outcome
  | .inr (.inr i) => Ω i

def Hidden : Action order a F → Type
  | .inl _ => Unit
  | .inr (.inl _) => Unit
  | .inr (.inr i) => K i

instance outcomeFintype (i : Action order a F) : Fintype (Outcome Ω i) := by
  rcases i with t | (⟨t,i⟩ | i) <;> simp only [Outcome] <;> infer_instance
instance outcomeDecidable (i : Action order a F) : DecidableEq (Outcome Ω i) := Classical.decEq _
instance hiddenFintype (i : Action order a F) : Fintype (Hidden K i) := by
  rcases i with t | (i | i) <;> simp only [Hidden] <;> infer_instance
instance hiddenDecidable (i : Action order a F) : DecidableEq (Hidden K i) := Classical.decEq _

variable (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))

/-- The actual schedule occurs only in semantics, never in admission. -/
def instruction (S : LegalSchedule order) : (i : Action order a F) →
    Instrument (Physical P a) (Physical P a) (Outcome Ω i) (Hidden K i)
  | .inl t =>
    { op := fun _ _ => (physicalExtension a
        (Instrument.ofChannel (isometryFamily (S.stepPhysical t) (S.stepPhysical_isClifford t).1))).op () ()
      complete := by
        simpa [Outcome,Hidden] using
          (physicalExtension a (Instrument.ofChannel
            (isometryFamily (S.stepPhysical t) (S.stepPhysical_isClifford t).1))).complete }
  | .inr (.inl ⟨t,i⟩) => nativeInstrument order a t.val i
  | .inr (.inr i) => physicalExtension a (localPhysicalInstrument (support i) (primitive i))

/-- Generic physically supported isometric evolution. The matrix may contain
T gates or other independently established local isometries; it is not
restricted to the older Clifford LegalSchedule. Lawfulness is its actual
isometry identity, not a desired source/target conclusion. -/
def localEvolution (t : Fin n)
    (U : CMatrix (Basis (Hole order t.val)) (Basis (Hole order t.val)))
    (hU : IsEncoding U) : Instrument (Basis P) (Basis P) Unit Unit :=
  chartInstrument (cutBasisEquiv (physicalCut order t.val)).symm
    ((Instrument.ofChannel (isometryFamily U hU)).withReference (Basis (Radiation order t.val)))

theorem localEvolution_operator (t : Fin n)
    (U : CMatrix (Basis (Hole order t.val)) (Basis (Hole order t.val)))
    (hU : IsEncoding U) :
    relocate (cutBasisEquiv (physicalCut order t.val)) ((localEvolution t U hU).op () ()) =
      (1 : CMatrix (Basis (Radiation order t.val)) _) ⊗ₖ U :=
  relocate_inverse _ _

theorem localEvolution_schedule_operator (S : LegalSchedule order) (t : Fin n) :
    (localEvolution t (cliffordCircuitMatrix (S.word t)) (cliffordCircuit_isClifford _).1).op () () =
      S.stepPhysical t := by
  have he := (localEvolution_operator t (cliffordCircuitMatrix (S.word t))
    (cliffordCircuit_isClifford _).1).trans (S.stepPhysical_cut t).symm
  have hi := congrArg (relocate (cutBasisEquiv (physicalCut order t.val)).symm) he
  simpa only [relocate_symm] using hi

def evolutionInstruction
    (U : ∀ t : Fin n, CMatrix (Basis (Hole order t.val)) (Basis (Hole order t.val)))
    (hU : ∀ t, IsEncoding (U t)) : (i : Action order a F) →
    Instrument (Physical P a) (Physical P a) (Outcome Ω i) (Hidden K i)
  | .inl t =>
    { op := fun _ _ => (physicalExtension a (localEvolution t (U t) (hU t))).op () ()
      complete := by
        simpa [Outcome,Hidden] using
          (physicalExtension a (localEvolution t (U t) (hU t))).complete }
  | .inr (.inl ⟨t,i⟩) => nativeInstrument order a t.val i
  | .inr (.inr i) => physicalExtension a (localPhysicalInstrument (support i) (primitive i))

/-- The old known-S semantics is an earned specialization of the broader
supported-isometry semantics, not its definition or the whole source class. -/
theorem instruction_evolution_operator (S : LegalSchedule order) (i : Action order a F)
    (h : Outcome Ω i) (k : Hidden K i) :
    (instruction Ω K support primitive S i).op h k =
      (evolutionInstruction Ω K support primitive
        (fun t => cliffordCircuitMatrix (S.word t))
        (fun t => (cliffordCircuit_isClifford _).1) i).op h k := by
  rcases i with t | (⟨t,i⟩ | i)
  · change (physicalExtension a (Instrument.ofChannel
      (isometryFamily (S.stepPhysical t) (S.stepPhysical_isClifford t).1))).op () () =
      (physicalExtension a (localEvolution t (cliffordCircuitMatrix (S.word t))
        (cliffordCircuit_isClifford _).1)).op () ()
    simp only [physicalExtension,chartInstrument,Instrument.withReference]
    rw [localEvolution_schedule_operator]
    rfl
  · rfl
  · rfl

abbrev VisibleHistory (w : List (Action order a F)) := History (Ω:=Outcome Ω) w
abbrev PrivateHistory (w : List (Action order a F)) := Private (K:=Hidden K) w

def evolutionProgram
    (U : ∀ t : Fin n, CMatrix (Basis (Hole order t.val)) (Basis (Hole order t.val)))
    (hU : ∀ t, IsEncoding (U t)) (w : List (Action order a F)) :=
  chronology (evolutionInstruction Ω K support primitive U hU) w

/-- Broad class-wide full quantum branch, valid for all admitted words and
all genuine local isometry matrices, without restricting observer T gates. -/
theorem evolution_reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (U : ∀ t : Fin n, CMatrix (Basis (Hole order t.val)) (Basis (Hole order t.val)))
    (hU : ∀ t, IsEncoding (U t)) (w : List (Action order a F))
    (h : VisibleHistory Ω w) (X : CMatrix (R × Physical P a) _) :
    ((evolutionProgram Ω K support primitive U hU w).withReference R).branch h X =
      branchFold (fun i => (evolutionInstruction Ω K support primitive U hU i).withReference R)
        w h X := chronology_reference_branch _ _ _ _

theorem evolution_reference_recorded_entry {R : Type} [Fintype R] [DecidableEq R]
    (U : ∀ t : Fin n, CMatrix (Basis (Hole order t.val)) (Basis (Hole order t.val)))
    (hU : ∀ t, IsEncoding (U t)) (w : List (Action order a F))
    (rho : Density (R × Physical P a)) (h g : VisibleHistory Ω w)
    (r s : R) (x y : Physical P a) :
    (((evolutionProgram Ω K support primitive U hU w).withReference R).recorded.apply rho).matrix
      (h,(r,x)) (g,(s,y)) =
      if h=g then branchFold
        (fun i => (evolutionInstruction Ω K support primitive U hU i).withReference R)
        w h rho.matrix (r,x) (s,y) else 0 :=
  chronology_reference_recorded_entry _ _ _ _ _ _ _ _ _

def realizedEvolution
    (U : ∀ t : Fin n, CMatrix (Basis (Hole order t.val)) (Basis (Hole order t.val)))
    (hU : ∀ t, IsEncoding (U t)) (w : List (Action order a F)) :=
  ((Instrument.ofChannel (prepare (P:=P) a)).comp
    (evolutionProgram Ω K support primitive U hU w)).comp
      (Instrument.ofChannel (discard (P:=P) a))

theorem realizedEvolution_reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (U : ∀ t : Fin n, CMatrix (Basis (Hole order t.val)) (Basis (Hole order t.val)))
    (hU : ∀ t, IsEncoding (U t)) (w : List (Action order a F))
    (h : VisibleHistory Ω w) (X : CMatrix (R × Basis P) _) :
    ((realizedEvolution Ω K support primitive U hU w).withReference R).branch (((),h),()) X =
      ((Instrument.ofChannel (discard (P:=P) a)).withReference R).branch ()
        (branchFold
          (fun i => (evolutionInstruction Ω K support primitive U hU i).withReference R)
          w h (((Instrument.ofChannel (prepare (P:=P) a)).withReference R).branch () X)) := by
  rw [realizedEvolution,reference_comp_branch,reference_comp_branch,evolution_reference_branch]

def program (S : LegalSchedule order) (w : List (Action order a F)) :
    Instrument (Physical P a) (Physical P a) (VisibleHistory Ω w) (PrivateHistory K w) :=
  chronology (instruction Ω K support primitive S) w

/-- Complete subnormalized poststate for EVERY whole visible chronology,
including zero histories. Hidden Kraus summands remain genuinely hidden. -/
theorem program_branch (S : LegalSchedule order) (w : List (Action order a F))
    (h : VisibleHistory Ω w) (X : CMatrix (Physical P a) _) :
    (program Ω K support primitive S w).branch h X =
      branchFold (instruction Ω K support primitive S) w h X :=
  chronology_branch _ _ _ _

theorem program_native_support (S : LegalSchedule order) (t : Fin (n+1))
    (i : MultiInstruction (Radiation order t.val ⊕ Fin a)) (h : i.Outcome) :
    relocate (nativeChart order a t.val)
      ((instruction Ω K support primitive S (native t i)).op h ()) =
      (1 : CMatrix (Basis (Hole order t.val)) _) ⊗ₖ i.instrument.op h () :=
  native_operator _ _ _ _ _

theorem program_infaller_support (S : LegalSchedule order) (i : Sigma F) (h : Ω i) (k : K i) :
    relocate (sumBasisEquiv P (Fin a))
      ((instruction Ω K support primitive S (.inr (.inr i))).op h k) =
      (localPhysicalInstrument (support i) (primitive i)).op h k ⊗ₖ
        (1 : CMatrix (Basis (Fin a)) _) :=
  physicalExtension_operator _ _ _ _

/-- Prefix identity is valid before the declared final ancillary discard. -/
theorem program_prefix_probability (S : LegalSchedule order)
    (u v : List (Action order a F)) (h : VisibleHistory Ω u) (rho : Density (Physical P a)) :
    (∑ g : VisibleHistory Ω v,
      (program Ω K support primitive S (u++v)).probability (historyAppend u v (h,g)) rho) =
      (program Ω K support primitive S u).probability h rho :=
  chronology_prefix_probability _ _ _ _ _

theorem program_reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (S : LegalSchedule order) (w : List (Action order a F))
    (h : VisibleHistory Ω w) (X : CMatrix (R × Physical P a) _) :
    ((program Ω K support primitive S w).withReference R).branch h X =
      branchFold (fun i => (instruction Ω K support primitive S i).withReference R) w h X :=
  chronology_reference_branch _ _ _ _

theorem program_reference_recorded_entry {R : Type} [Fintype R] [DecidableEq R]
    (S : LegalSchedule order) (w : List (Action order a F))
    (rho : Density (R × Physical P a)) (h g : VisibleHistory Ω w)
    (r s : R) (x y : Physical P a) :
    (((program Ω K support primitive S w).withReference R).recorded.apply rho).matrix
      (h,(r,x)) (g,(s,y)) =
      if h=g then branchFold
        (fun i => (instruction Ω K support primitive S i).withReference R)
        w h rho.matrix (r,x) (s,y) else 0 :=
  chronology_reference_recorded_entry _ _ _ _ _ _ _ _ _

/-- Actual zero preparation, complete inserted chronology, and declared
end discard. The input AND output are the original full physical P register,
so different ancillary capacities can be externally tagged on one carrier. -/
def realized (S : LegalSchedule order) (w : List (Action order a F)) :=
  ((Instrument.ofChannel (prepare (P:=P) a)).comp (program Ω K support primitive S w)).comp
    (Instrument.ofChannel (discard (P:=P) a))

theorem realized_branch (S : LegalSchedule order) (w : List (Action order a F))
    (h : VisibleHistory Ω w) (X : CMatrix (Basis P) _) :
    (realized Ω K support primitive S w).branch (((),h),()) X =
      krausMap (discard (P:=P) a).op
        (branchFold (instruction Ω K support primitive S) w h (krausMap (prepare (P:=P) a).op X)) := by
  rw [realized,Instrument.comp_branch,Instrument.comp_branch,program_branch]
  rfl

def readout {B : Type} [Fintype B] [DecidableEq B] (S : LegalSchedule order)
    (w : List (Action order a F)) (decode : VisibleHistory Ω w → B) (rho : Density (Basis P)) :
    FiniteLaw B :=
  ((realized Ω K support primitive S w).outcomeLaw rho).push (fun h => decode h.1.2)

/-- Declared final output discard preserves the complete existing record
law, including all free handlers of that whole chronology. -/
theorem readout_return {B : Type} [Fintype B] [DecidableEq B] (S : LegalSchedule order)
    (w : List (Action order a F)) (decode : VisibleHistory Ω w → B) (rho : Density (Basis P)) :
    readout Ω K support primitive S w decode rho =
      ((program Ω K support primitive S w).outcomeLaw ((prepare a).apply rho)).push decode := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : (Unit × VisibleHistory Ω w) × Unit,
    if decode h.1.2=b then (realized Ω K support primitive S w).probability h rho else 0) = _
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,realized]
  change (∑ h : VisibleHistory Ω w, if decode h=b then
    (((Instrument.ofChannel (prepare (P:=P) a)).comp
      (program Ω K support primitive S w)).comp
        (Instrument.ofChannel (discard (P:=P) a))).probability (((),h),()) rho else 0) = _
  simp only [Instrument.trailing_channel_probability,Instrument.leading_channel_probability]
  rfl

theorem realized_reference_recorded_entry {R : Type} [Fintype R] [DecidableEq R]
    (S : LegalSchedule order) (w : List (Action order a F)) (rho : Density (R × Basis P))
    (h g : (Unit × VisibleHistory Ω w) × Unit) (r s : R) (x y : Basis P) :
    (((realized Ω K support primitive S w).withReference R).recorded.apply rho).matrix
      (h,(r,x)) (g,(s,y)) =
      if h=g then
        (((realized Ω K support primitive S w).withReference R).branch h rho.matrix) (r,x) (s,y)
      else 0 := Instrument.recorded_entry _ _ _ _ _ _

/-- Full unnormalized reference branch through the actual three physical
stages, with private preparation/trace Kraus labels distinct from records. -/
theorem realized_reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (S : LegalSchedule order) (w : List (Action order a F))
    (h : VisibleHistory Ω w) (X : CMatrix (R × Basis P) _) :
    ((realized Ω K support primitive S w).withReference R).branch (((),h),()) X =
      ((Instrument.ofChannel (discard (P:=P) a)).withReference R).branch ()
        (branchFold (fun i => (instruction Ω K support primitive S i).withReference R)
          w h (((Instrument.ofChannel (prepare (P:=P) a)).withReference R).branch () X)) := by
  rw [realized,reference_comp_branch,reference_comp_branch,program_reference_branch]

def augmentedMatrix (a : ℕ) (U : CMatrix (Basis P) (Basis P)) :
    CMatrix (Physical P a) (Physical P a) :=
  relocate (sumBasisEquiv P (Fin a)).symm (U ⊗ₖ (1 : CMatrix (Basis (Fin a)) _))

theorem augmentedMatrix_one (a : ℕ) : augmentedMatrix (P:=P) a 1 = 1 := by
  simp [augmentedMatrix,Matrix.one_kronecker_one,relocate_one]

theorem augmentedMatrix_mul (a : ℕ) (U V : CMatrix (Basis P) _) :
    augmentedMatrix a (U*V) = augmentedMatrix a U * augmentedMatrix a V := by
  simp only [augmentedMatrix,← relocate_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem tick_operator (S : LegalSchedule order) (t : Fin n) (h : PUnit) :
    (instruction Ω K support primitive S (tick (a:=a) (F:=F) t)).op h () =
      augmentedMatrix a (S.stepPhysical t) := by
  have hp := physicalExtension_operator a
    (Instrument.ofChannel (isometryFamily (S.stepPhysical t) (S.stepPhysical_isClifford t).1)) () ()
  have hi := congrArg (relocate (sumBasisEquiv P (Fin a)).symm) hp
  simpa only [relocate_symm,augmentedMatrix] using hi

theorem tick_branch (S : LegalSchedule order) (t : Fin n) (h : PUnit)
    (X : CMatrix (Physical P a) _) :
    (instruction Ω K support primitive S (tick (a:=a) (F:=F) t)).branch h X =
      augmentedMatrix a (S.stepPhysical t)*X*(augmentedMatrix a (S.stepPhysical t))ᴴ := by
  change (∑ k : Unit,
    (instruction Ω K support primitive S (tick (a:=a) (F:=F) t)).op h k * X *
      ((instruction Ω K support primitive S (tick (a:=a) (F:=F) t)).op h k)ᴴ) = _
  simp only [Fintype.sum_unique]
  rw [show (default : Unit) = () from rfl, tick_operator]

/-- Bare evolution is the actual chronological tick word, not a separate
supplied "returns S.state" field. This equality holds on arbitrary blocks. -/
theorem bare_branch (S : LegalSchedule order) (t : ℕ) (ht : t≤n)
    (h : VisibleHistory Ω (bareWord order a F t ht)) (X : CMatrix (Physical P a) _) :
    (program Ω K support primitive S (bareWord order a F t ht)).branch h X =
      augmentedMatrix a (S.cumulative t)*X*(augmentedMatrix a (S.cumulative t))ᴴ := by
  induction t generalizing X with
  | zero => simp [program,chronology_branch,branchFold,bareWord,LegalSchedule.cumulative,
      augmentedMatrix_one]
  | succ t ih =>
    let ht' : t<n := by omega
    change (chronology (instruction Ω K support primitive S)
      (bareWord order a F t (by omega) ++ [tick ⟨t,ht'⟩])).branch h X = _
    obtain ⟨⟨p,q⟩,rfl⟩ := (historyAppend (Ω:=Outcome Ω)
      (bareWord order a F t (by omega)) [tick ⟨t,ht'⟩]).surjective h
    rw [chronology_append_branch]
    change (chronology (instruction Ω K support primitive S) [tick ⟨t,ht'⟩]).branch q
      ((program Ω K support primitive S (bareWord order a F t (by omega))).branch p X) = _
    rw [ih]
    rw [chronology_branch]
    change (instruction Ω K support primitive S (tick ⟨t,ht'⟩)).branch q.1 _ = _
    rw [tick_branch]
    have hc : augmentedMatrix a (S.cumulative (t+1)) =
        augmentedMatrix a (S.stepPhysical ⟨t,ht'⟩)*augmentedMatrix a (S.cumulative t) := by
      rw [LegalSchedule.cumulative,dif_pos ht',augmentedMatrix_mul]
    rw [hc,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

private theorem trace_tensor_basis {I T : Type} [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T] (X : CMatrix I I) (t : T) :
    partialTraceRight (X ⊗ₖ (basisState t).matrix) = X := by
  ext i j
  simp [partialTraceRight,Matrix.kronecker_apply,basisState,Density.pure,Matrix.vecMulVec]

/-- Actual fresh preparation and actual final discard cancel the untouched
ancillary spectator, rather than assuming a padded-source equivalence. -/
theorem ancillary_sandwich (a : ℕ) (U X : CMatrix (Basis P) _) :
    krausMap (discard (P:=P) a).op
      (augmentedMatrix a U * (krausMap (prepare (P:=P) a).op X) * (augmentedMatrix a U)ᴴ) =
      U*X*Uᴴ := by
  have hp : krausMap (prepare (P:=P) a).op X =
      relocate (sumBasisEquiv P (Fin a)).symm
        (X ⊗ₖ (basisState (zeroWord (Fin a))).matrix) :=
    appendBasisFamily_map _ _ _
  rw [hp]
  have hm : augmentedMatrix a U *
      relocate (sumBasisEquiv P (Fin a)).symm
        (X ⊗ₖ (basisState (zeroWord (Fin a))).matrix) * (augmentedMatrix a U)ᴴ =
      relocate (sumBasisEquiv P (Fin a)).symm
        ((U*X*Uᴴ) ⊗ₖ (basisState (zeroWord (Fin a))).matrix) := by
    unfold augmentedMatrix
    rw [← relocate_adjoint,← relocate_mul,← relocate_mul]
    congr 1
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [hm]
  change krausMap (traceFamily (sumBasisEquiv P (Fin a))).op _ = _
  rw [traceFamily_map]
  change partialTraceRight (relocate (sumBasisEquiv P (Fin a))
    (relocate (sumBasisEquiv P (Fin a)).symm
      ((U*X*Uᴴ) ⊗ₖ (basisState (zeroWord (Fin a))).matrix))) = _
  rw [relocate_inverse]
  exact trace_tensor_basis _ _

theorem bare_realized_branch (S : LegalSchedule order) (t : ℕ) (ht : t≤n)
    (h : VisibleHistory Ω (bareWord order a F t ht)) (X : CMatrix (Basis P) _) :
    (realized Ω K support primitive S (bareWord order a F t ht)).branch (((),h),()) X =
      S.cumulative t*X*(S.cumulative t)ᴴ := by
  rw [realized,Instrument.comp_branch,Instrument.comp_branch]
  change krausMap (discard (P:=P) a).op
    ((program Ω K support primitive S (bareWord order a F t ht)).branch h
      (krausMap (prepare (P:=P) a).op X)) = _
  rw [bare_branch]
  exact ancillary_sandwich _ _ _

/-- General reference-block identity retains every off-diagonal reference
entry; the reference is never an accessible instruction argument. -/
theorem reference_branch_block {I O Ψ L R : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype Ψ] [DecidableEq Ψ] [Fintype L]
    [Fintype R] [DecidableEq R] (M : Instrument I O Ψ L) (h : Ψ)
    (X : CMatrix (R × I) _) (r s : R) (o p : O) :
    (M.withReference R).branch h X (r,o) (s,p) =
      M.branch h (fun i j => X (r,i) (s,j)) o p := by
  simp [Instrument.branch,krausMap,Instrument.withReference,Matrix.sum_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite,Finset.sum_mul]

theorem bare_reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (S : LegalSchedule order) (t : ℕ) (ht : t≤n)
    (h : VisibleHistory Ω (bareWord order a F t ht)) (X : CMatrix (R × Basis P) _) :
    ((realized Ω K support primitive S (bareWord order a F t ht)).withReference R).branch
      (((),h),()) X =
      ((1 : CMatrix R R) ⊗ₖ S.cumulative t)*X*
        (((1 : CMatrix R R) ⊗ₖ S.cumulative t))ᴴ := by
  ext ⟨r,p⟩ ⟨s,q⟩
  rw [reference_branch_block,bare_realized_branch]
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite]

/-- Exact original known-S state return for arbitrary correlated physical
inputs, including all inaccessible E/Ref/E_F in the untouched factor. -/
theorem original_bare_source {E : Type} [Fintype E] [DecidableEq E]
    (S : LegalSchedule order) (rho : Density (Basis P × Basis E))
    (t : ℕ) (ht : t≤n) (h : VisibleHistory Ω (bareWord order a F t ht)) :
    ((realized Ω K support primitive S (bareWord order a F t ht)).withReference (Basis E)).branch
      (((),h),()) (rho.reindex (Equiv.prodComm _ _)).matrix =
      ((S.state rho t).reindex (Equiv.prodComm _ _)).matrix := by
  rw [bare_reference_branch]
  ext ⟨e,p⟩ ⟨f,q⟩
  simp [LegalSchedule.state,Density.encode,Density.reindex,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite]

#print axioms Physical
#print axioms prepare
#print axioms discard
#print axioms prepare_reference
#print axioms discard_reference
#print axioms nativeCut
#print axioms nativeChart
#print axioms nativeInstrument
#print axioms native_operator
#print axioms physicalExtension
#print axioms physicalExtension_operator
#print axioms localPhysicalInstrument
#print axioms localPhysical_operator
#print axioms Outcome
#print axioms Hidden
#print axioms outcomeFintype
#print axioms outcomeDecidable
#print axioms hiddenFintype
#print axioms hiddenDecidable
#print axioms instruction
#print axioms localEvolution
#print axioms localEvolution_operator
#print axioms localEvolution_schedule_operator
#print axioms evolutionInstruction
#print axioms instruction_evolution_operator
#print axioms VisibleHistory
#print axioms PrivateHistory
#print axioms evolutionProgram
#print axioms evolution_reference_branch
#print axioms evolution_reference_recorded_entry
#print axioms realizedEvolution
#print axioms realizedEvolution_reference_branch
#print axioms program
#print axioms program_branch
#print axioms program_native_support
#print axioms program_infaller_support
#print axioms program_prefix_probability
#print axioms program_reference_branch
#print axioms program_reference_recorded_entry
#print axioms realized
#print axioms realized_branch
#print axioms readout
#print axioms readout_return
#print axioms realized_reference_recorded_entry
#print axioms realized_reference_branch
#print axioms augmentedMatrix
#print axioms augmentedMatrix_one
#print axioms augmentedMatrix_mul
#print axioms tick_operator
#print axioms tick_branch
#print axioms bare_branch
#print axioms ancillary_sandwich
#print axioms bare_realized_branch
#print axioms reference_branch_block
#print axioms bare_reference_branch
#print axioms original_bare_source

end SixBirdsBH.Closure.TemporalSource
