import SixBirdsBH.Interior.NonIsometric
import B3.Capacity.GrowingInstance
import B3.CollisionWitness

/-! Complete classical density-DESCRIPTION adapter for the actual two-stage
acquired host. The four full rational matrices are the actual densities of
V's four normalized columns. The fixed terminal compiler sees only the
already acquired buffer and discards it. Future reads use the density table,
not a source/history argument or an uncounted old buffer. No measurement of
an unknown nonorthogonal quantum state is asserted. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Interior.Record
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Interior.NonIsometric
open B3 B3.Access B3.Growing B3.Residual B3.Capacity

def codeDescription : Fin 4 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![![![1,0],![0,0]], ![![0,0],![0,1]],
    ![![9/25,12/25],![12/25,16/25]], ![![16/25,-12/25],![-12/25,9/25]]]

def descriptionIndex (M : Matrix (Fin 2) (Fin 2) ℚ) : Fin 4 :=
  if M 0 0=1 then 0 else if M 0 0=0 then 1 else if M 0 0=9/25 then 2 else 3

theorem description_index_return (i : Fin 4) : descriptionIndex (codeDescription i)=i := by
  fin_cases i <;> norm_num [descriptionIndex,codeDescription,Matrix.cons_val] <;> rfl

theorem description_injective : Function.Injective codeDescription := by
  intro a b he
  have h := congrArg descriptionIndex he
  simpa only [description_index_return] using h

abbrev Record := {M : Matrix (Fin 2) (Fin 2) ℚ // ∃ i,codeDescription i=M}
def recordOfIndex (i : Fin 4) : Record := ⟨codeDescription i,⟨i,rfl⟩⟩
def recordIndex (r : Record) : Fin 4 := descriptionIndex r.val

theorem record_index_return (i : Fin 4) : recordIndex (recordOfIndex i)=i :=
  description_index_return i

theorem record_roundtrip (r : Record) : recordOfIndex (recordIndex r)=r := by
  rcases r with ⟨M,i,hi⟩
  subst M
  exact congrArg recordOfIndex (record_index_return i)

def column (i : Fin 4) : Fin 2 → ℂ := fun j => V j i
theorem column_normalized (i : Fin 4) : ∑j,column i j*star (column i j)=1 := by
  fin_cases i <;> norm_num [column,V,Fin.sum_univ_succ,Matrix.cons_val,map_ofNat]
def codeDensity (i : Fin 4) : Density (Fin 2) := Density.pure (column i) (column_normalized i)

/-- Exact matrix return, tying the serialized objects to the original V. -/
theorem actual_code_description (i : Fin 4) (a b : Fin 2) :
    (codeDensity i).matrix a b=(codeDescription i a b : ℂ) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [codeDensity,Density.pure,column,V,codeDescription,Matrix.vecMulVec,Matrix.cons_val,map_ofNat]

def recordDensity (r : Record) : Density (Fin 2) := codeDensity (recordIndex r)
theorem record_density_matrix (r : Record) (a b : Fin 2) :
    (recordDensity r).matrix a b=(r.val a b : ℂ) := by
  rcases r with ⟨M,i,hi⟩
  subst M
  exact (congrArg (fun j => (codeDensity j).matrix a b) (record_index_return i)).trans
    (actual_code_description i a b)

theorem record_density_faithful : Function.Injective recordDensity := by
  intro a b he
  apply Subtype.ext
  ext i j
  have h := congrArg (fun ρ : Density (Fin 2) => ρ.matrix i j) he
  change (recordDensity a).matrix i j=(recordDensity b).matrix i j at h
  rw [record_density_matrix,record_density_matrix] at h
  exact_mod_cast h

def pairIndex (a b : Bool) : Fin 4 := if a then (if b then 3 else 2) else (if b then 1 else 0)
def firstBit (i : Fin 4) : Bool := Decidable.decide (2 ≤ i.val)
def secondBit (i : Fin 4) : Bool := Decidable.decide (i.val%2=1)
def recordRead (r : Record) (i : Nat) : Bool := if i=0 then firstBit (recordIndex r) else secondBit (recordIndex r)
def historyIndex (x : B3.Ports.Vec 2) : Fin 4 := pairIndex (B3.Ports.read x 0) (B3.Ports.read x 1)
def historyRecord (x : B3.Ports.Vec 2) : Record := recordOfIndex (historyIndex x)

theorem record_history_read (x : B3.Ports.Vec 2) (i : Fin 2) :
    recordRead (historyRecord x) i.val=B3.Ports.read x i := by
  cases x with
  | snoc y b => cases y with
    | snoc z a => cases z;cases a <;> cases b <;> fin_cases i <;>
        norm_num [recordRead,historyRecord,historyIndex,pairIndex,firstBit,secondBit,
          record_index_return,B3.Ports.read]

/-- The candidate handler is fixed, pure and source free. It receives only a
complete rational density description and the requested event. -/
def recordProgram (r : Record) (e : Event) : Program (Outcome Record Output) :=
  match e with
  | .read n i => if n=2 ∧ i<2 then .pure (.ok r (.bit (recordRead r i)))
      else .pure (.stop .outsideSignature)
  | _ => .pure (.stop .outsideSignature)

def candidate : ReadCandidate 2 Record where
  program := recordProgram
  endpoint x := (historyRecord x,B3.AcquiredPrefixes.usedBefore 2,2)

theorem candidate_onepass : OnePass candidate := by
  intro x i
  exact B3.Capacity.GrowingInstance.key_member 2 i

theorem candidate_readfaithful : ReadFaithful candidate := by
  intro x i
  have hi := i.isLt
  simp [candidate,run,gatedStep,recordProgram,hi,eval,record_history_read]

theorem record_read_no_query (r : Record) (i : Fin 2) :
    maxQueries (recordProgram r (.read 2 i.val))=0 := by
  simp [recordProgram,i.isLt,maxQueries]

/-- Fixed TERMINAL compiler: no history, world or journal argument. This is
not a claim that an unknown quantum code density can be measured exactly. -/
def finalize (xs : Buffer) : Record :=
  match xs with
  | [b,a] => recordOfIndex (pairIndex a b)
  | _ => recordOfIndex 0

theorem finalize_actual_buffer (x : B3.Ports.Vec 2) :
    finalize (B3.Acquisition.encode x)=historyRecord x := by
  cases x with
  | snoc y b => cases y with
    | snoc z a => cases z; rfl

def acquiredSession (x : B3.Ports.Vec 2) :=
  B3.Online.execute B3.AcquiredPrefixes.environment (worldOf x)
    B3.Acquisition.hostCode 0 (B3.Online.start () ([] : Buffer) [] [])
    (B3.AcquiredPrefixes.requests 0 2)

/-- Actual intermediate work states, not an endpoint-success field. The
fixed acquisition program consumes exactly the released prefixes; the later
terminal density compiler is the same for all four unknown histories. -/
theorem actual_prefix_worktrace (x : B3.Ports.Vec 2) (n : Nat) :
    let s := B3.Online.execute B3.AcquiredPrefixes.environment (worldOf x)
      B3.Acquisition.hostCode 0 (B3.Online.start () ([] : Buffer) [] [])
      (B3.AcquiredPrefixes.requests 0 n)
    s.state=B3.AcquiredPrefixes.buffer (answers x) n ∧
    s.used=B3.AcquiredPrefixes.usedBefore n ∧ s.stop=none := by
  simpa only [Nat.zero_add,worldOf] using
    B3.AcquiredPrefixes.B3_T3_all_acquisition_prefixes (answers x) 0 n
      (B3.Online.start () ([] : Buffer) [] []) rfl rfl rfl

def compiledEndpoint (x : B3.Ports.Vec 2) : Config Record :=
  (finalize (acquiredSession x).state,(acquiredSession x).used,2)

/-- The endpoint is earned from the SAME actual causal acquisition program
for every unknown history, then fixed classical terminal reencoding. -/
theorem actual_acquisition_endpoint (x : B3.Ports.Vec 2) :
    compiledEndpoint x=candidate.endpoint x ∧ (acquiredSession x).stop=none := by
  have h := B3.Capacity.GrowingInstance.B3_T5_actual_endpoint x
  change (acquiredSession x).state=B3.Acquisition.encode x ∧
    (acquiredSession x).used=B3.AcquiredPrefixes.usedBefore 2 ∧
    (acquiredSession x).stop=none at h
  constructor
  · simp only [compiledEndpoint,candidate,h.1,h.2.1,finalize_actual_buffer]
  · exact h.2.2

theorem actual_acquisition_word : B3.AcquiredPrefixes.requests 0 2=
    [.install 0 (B3.AcquiredPrefixes.key 0),.install 1 (B3.AcquiredPrefixes.key 1)] := rfl

/-- Release-respecting causality survives the fixed terminal compiler. The
unknown history never selects a different acquisition program or compiler. -/
theorem terminal_compiler_causal (a b : World)
    (h : ReleasedEq B3.AcquiredPrefixes.environment a b 2) :
    finalize (B3.Online.execute B3.AcquiredPrefixes.environment a
      B3.Acquisition.hostCode 0 (B3.Online.start () ([] : Buffer) [] [])
      (B3.AcquiredPrefixes.requests 0 2)).state=
    finalize (B3.Online.execute B3.AcquiredPrefixes.environment b
      B3.Acquisition.hostCode 0 (B3.Online.start () ([] : Buffer) [] [])
      (B3.AcquiredPrefixes.requests 0 2)).state := by
  have he := B3.Online.B3_T1_prefix B3.Acquisition.hostCode
    (B3.Online.start () ([] : Buffer) [] [])
    (B3.AcquiredPrefixes.requests 0 2) (B3.AcquiredPrefixes.requests 0 2) 2 0 rfl h
  simpa [B3.AcquiredPrefixes.requests] using congrArg (fun s => finalize s.state) he

def store (c : Config Record) : Image :=
  (B3.Capacity.GrowingInstance.control c.2.1 c.2.2,
    [firstBit (recordIndex c.1),secondBit (recordIndex c.1)],[],[],[],[])

/-- The loader receives ONLY the complete six-lane image. It reuses the
proved self-delimiting control parser and rejects any non-two-bit payload. -/
def load (v : Image) : Option (Config Record) := do
  let c ← B3.Capacity.GrowingInstance.load v
  match c.1 with
  | [a,b] => some (recordOfIndex (pairIndex a b),c.2.1,c.2.2)
  | _ => none

theorem record_bits_return (r : Record) :
    pairIndex (firstBit (recordIndex r)) (secondBit (recordIndex r))=recordIndex r := by
  generalize recordIndex r=i
  fin_cases i <;> norm_num [pairIndex,firstBit,secondBit] <;> rfl

theorem complete_boundary_roundtrip (c : Config Record) : load (store c)=some c := by
  rcases c with ⟨r,u,t⟩
  have h := B3.Capacity.GrowingInstance.complete_boundary_roundtrip
    ([firstBit (recordIndex r),secondBit (recordIndex r)],u,t)
  change B3.Capacity.GrowingInstance.load (store (r,u,t))=
    some ([firstBit (recordIndex r),secondBit (recordIndex r)],u,t) at h
  simp only [load,h,Option.bind_some]
  change some (recordOfIndex (pairIndex (firstBit (recordIndex r))
    (secondBit (recordIndex r))),u,t)=some (r,u,t)
  rw [record_bits_return,record_roundtrip]

def representation : Representation candidate where
  store := store
  load := load
  roundtrip x := complete_boundary_roundtrip _

theorem image_only_loaded_read (x : B3.Ports.Vec 2) (i : Fin 2) :
    (load (store (candidate.endpoint x))).map (fun c => recordRead c.1 i.val)=
      some (B3.Ports.read x i) := by
  rw [complete_boundary_roundtrip]
  exact congrArg some (record_history_read x i)

def widths : Widths := (13,2,0,0,0,0)
theorem actual_bounded : Bounded candidate representation widths := by
  intro x
  norm_num [Fits,widths,representation,store,candidate,
    B3.AcquiredPrefixes.usedBefore,B3.AcquiredPrefixes.key,
    B3.Capacity.GrowingInstance.control,B3.Capacity.GrowingInstance.putKeys,
    B3.Capacity.GrowingInstance.putKey,B3.Capacity.Codec.unary]

theorem actual_capacity : 2^2≤slots widths :=
  B3_T4_capacity candidate representation candidate_onepass candidate_readfaithful widths actual_bounded
theorem actual_slots : slots widths=114681 := by decide
theorem actual_obstruction_stage : B3.Uniform.obstructionStage widths=22 := by decide

/-- General H7 consequence with its original quantifiers. This does NOT
assert that the four-density stage-two carrier can represent 2^22 histories. -/
theorem arbitrary_complete_record_capacity {n : Nat} {C : Type}
    (c : ReadCandidate n C) (r : Representation c) (b : Widths)
    (hp : OnePass c) (hf : ReadFaithful c) (hb : Bounded c r b) : 2^n≤slots b :=
  B3_T4_capacity c r hp hf b hb

theorem arbitrary_record_obstruction_at_22 (C : Type)
    (c : ReadCandidate 22 C) (r : Representation c) :
    ¬(OnePass c ∧ ReadFaithful c ∧ Bounded c r widths) := by
  exact B3.Uniform.B3_T5_bounded_impossible c r widths
    (by rw [actual_slots];norm_num)

def zeroWidths : Widths := (0,0,0,0,0,0)
def constantImage (_ : B3.Ports.Vec 2) : Image := ([],[],[],[],[],[])

/-- The actual finite image checker returns an equal-image pair and a
differing REQUIRED read. This table is an incomplete control, not a claimed
complete compressed representation of the four density descriptions. -/
theorem actual_small_image_collision :
    ∃ x y i,B3.Collision.witness constantImage=some (x,y,i) ∧
      constantImage x=constantImage y ∧ B3.Ports.read x i≠B3.Ports.read y i := by
  exact B3.Collision.B3_T5_witness constantImage zeroWidths
    (by intro x;norm_num [Fits,constantImage,zeroWidths])
    (by decide)

theorem actual_no_complete_zero_representation (r : Representation candidate) :
    ¬Bounded candidate r zeroWidths := by
  intro hb
  exact (B3.Uniform.B3_T5_bounded_impossible candidate r zeroWidths (by decide))
    ⟨candidate_onepass,candidate_readfaithful,hb⟩

end SixBirdsBH.Interior.Record
