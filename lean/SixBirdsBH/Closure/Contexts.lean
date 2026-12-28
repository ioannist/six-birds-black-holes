import SixBirdsBH.Closure.TemporalProgram

/-! The actual finite context class of the independently fixed temporal
syntax. A context chooses a bounded fresh pool and ONE admitted complete
chronology, never a source label or a successful target. End clock is earned
by scanning the legal word. All free whole-record handlers are retained as
functions of the actual visible history; private Kraus indices are not record
arguments. A Sigma of contexts/handlers is a class of choices, not a product
of simultaneously sampled incompatible contexts. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Closure.Contexts

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Closure.TemporalProgram
attribute [local instance] Classical.propDecidable

variable {P : Type} {n : ℕ} [Fintype P] [DecidableEq P]
  (order : P ≃ Fin n) (cap : ℕ) (F : Fin (n+1) → Type) [∀ t, Fintype (F t)] (lim : Limits)

/-- Ancillary choice and actual membership in the finite admitted-word set.
No state, dynamics, target, success or access conclusion occurs in this type. -/
abbrev Context :=
  Σ a : Fin (cap+1), {w : List (Action order a.val F) // w ∈ admittedWords order a.val F lim 0}

instance contextFintype : Fintype (Context order cap F lim) := by
  unfold Context
  infer_instance

instance contextDecidable : DecidableEq (Context order cap F lim) := Classical.decEq _

theorem context_ancilla_bound (c : Context order cap F lim) : c.1.val ≤ cap := by
  have h := c.1.isLt
  omega

theorem context_admissible (c : Context order cap F lim) : Admissible lim 0 c.2.val :=
  (mem_admittedWords order c.1.val F lim 0 c.2.val).mp c.2.property

def makeContext (a : ℕ) (ha : a≤cap) (w : List (Action order a F))
    (hw : Admissible lim 0 w) : Context order cap F lim :=
  ⟨⟨a,by omega⟩,⟨w,(mem_admittedWords order a F lim 0 w).mpr hw⟩⟩

/-- Exact constructor coverage, retaining heterogeneous word types through
HEq rather than identifying histories from different ancillary carriers. -/
theorem context_coverage (a : ℕ) (w : List (Action order a F)) :
    (∃ c : Context order cap F lim, c.1.val=a ∧ HEq c.2.val w) ↔
      a≤cap ∧ Admissible lim 0 w := by
  constructor
  · rintro ⟨⟨b,⟨v,hv⟩⟩,ha,he⟩
    dsimp at ha
    subst a
    have hw : v=w := eq_of_heq he
    subst w
    exact ⟨by have h:=b.isLt; omega,(mem_admittedWords order b.val F lim 0 v).mp hv⟩
  · rintro ⟨ha,hw⟩
    exact ⟨makeContext order cap F lim a ha w hw,rfl,HEq.rfl⟩

/-- All of the ORIGINAL exact bounds and causal chronology tests, with no
denotational or target-dependent admission filter hidden in the class. -/
theorem context_coverage_bounds (a : ℕ) (w : List (Action order a F)) :
    (∃ c : Context order cap F lim, c.1.val=a ∧ HEq c.2.val w) ↔
      a≤cap ∧ LegalFrom 0 w ∧ w.length≤lim.length ∧
      wordCost (nativeWordCost (fun _ _ => 1)) w≤lim.nativeInstructions ∧
      wordCost (nativeWordCost (fun _ i => if i.isGate then 1 else 0)) w≤lim.nativeGateLayers ∧
      wordCost (nativeWordCost (fun _ i => i.gateCount)) w≤lim.nativeGates ∧
      wordCost (nativeWordCost (fun _ i => if i.isGate then 0 else 1)) w≤lim.nativeMeasurements ∧
      wordCost (nativeWordCost (fun _ i => i.tCount)) w≤lim.nativeTGates ∧
      wordCost infallerCost w≤lim.infallerPrimitives := by
  rw [context_coverage]
  rfl

variable {order cap F lim}

def tickWeight {a : ℕ} : Action order a F → ℕ
  | .inl _ => 1
  | _ => 0

/-- End clock is a computed scan, rather than a context field or premise. -/
def finishClock {a : ℕ} : ℕ → List (Action order a F) → ℕ
  | start,[] => start
  | _,i::w => finishClock (actionAfter i) w

private theorem action_after_bound {a : ℕ} (i : Action order a F) : actionAfter i≤n := by
  rcases i with t | (⟨t,j⟩ | ⟨t,j⟩)
  · have h:=t.isLt; simp only [actionAfter]; omega
  · have h:=t.isLt; simp only [actionAfter,actionClock]; omega
  · have h:=t.isLt; simp only [actionAfter,actionClock]; omega

/-- Legal chronology earns BOTH the finite-clock bound and the exact
interpretation as start plus the number of physical tick instructions. -/
theorem legal_finish {a : ℕ} (start : ℕ) (w : List (Action order a F))
    (hs : start≤n) (hw : LegalFrom start w) :
    finishClock start w≤n ∧ finishClock start w=start+wordCost tickWeight w := by
  induction w generalizing start with
  | nil => exact ⟨hs,by simp [finishClock,wordCost]⟩
  | cons i w ih =>
    obtain ⟨hi,hw⟩:=hw
    obtain ⟨hb,he⟩:=ih (actionAfter i) (action_after_bound i) hw
    refine ⟨hb,?_⟩
    change finishClock (actionAfter i) w=start+wordCost tickWeight (i::w)
    rw [he]
    have ha : actionAfter i=actionClock i+tickWeight i := by
      rcases i with t | (⟨t,j⟩ | ⟨t,j⟩) <;> simp [actionAfter,actionClock,tickWeight]
    rw [ha,hi]
    simp [wordCost,Nat.add_assoc]

variable (order cap F lim)

def endClock (c : Context order cap F lim) : Fin (n+1) :=
  ⟨finishClock 0 c.2.val,by
    have h := (legal_finish 0 c.2.val (Nat.zero_le n) (context_admissible order cap F lim c).1).1
    omega⟩

theorem endClock_eq_tick_count (c : Context order cap F lim) :
    (endClock order cap F lim c).val=wordCost tickWeight c.2.val := by
  have h := (legal_finish 0 c.2.val (Nat.zero_le n) (context_admissible order cap F lim c).1).2
  simpa only [endClock,zero_add] using h

def idle : Context order cap F lim :=
  makeContext order cap F lim 0 (Nat.zero_le cap) [] (admissible_nil lim 0)

instance contextInhabited : Inhabited (Context order cap F lim) := ⟨idle order cap F lim⟩

theorem idle_spec :
    (idle order cap F lim).1.val=0 ∧
    HEq (idle order cap F lim).2.val ([] : List (Action order 0 F)) ∧
    (endClock order cap F lim (idle order cap F lim)).val=0 := by
  exact ⟨rfl,HEq.rfl,rfl⟩

section WholeHandlers

variable (Ω : ∀ a : Fin (cap+1), Action order a.val F → Type)
  [∀ a i, Fintype (Ω a i)] [∀ a i, DecidableEq (Ω a i)]

abbrev Visible (c : Context order cap F lim) := History (Ω:=Ω c.1) c.2.val

/-- EVERY function on the actual complete visible chronology, with no
success/target/finite-bin factorization restriction. -/
abbrev Handler (B : Type) (c : Context order cap F lim) := Visible order cap F lim Ω c → B

abbrev HandledContext (B : Type) :=
  Σ c : Context order cap F lim, Handler order cap F lim Ω B c

instance handledContextFintype {B : Type} [Fintype B] :
    Fintype (HandledContext order cap F lim Ω B) := by
  unfold HandledContext Handler Visible
  infer_instance

instance handledContextDecidable {B : Type} [Fintype B] :
    DecidableEq (HandledContext order cap F lim Ω B) := Classical.decEq _

theorem handler_coverage {B : Type} (c : Context order cap F lim)
    (f : Visible order cap F lim Ω c → B) :
    ∃ d : HandledContext order cap F lim Ω B, d.1=c ∧ HEq d.2 f :=
  ⟨⟨c,f⟩,rfl,HEq.rfl⟩

variable {I : Fin (cap+1) → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
  {K : ∀ a : Fin (cap+1), Action order a.val F → Type}
  [∀ a i, Fintype (K a i)] [∀ a i, DecidableEq (K a i)]

/-- Consume ACTUAL primitive instruments on their true heterogeneous
ancillary carriers. The checked chronological compiler constructs the whole
instrument; its law is not supplied as a context field. -/
def handlerReadout {B : Type} [Fintype B] [DecidableEq B]
    (M : ∀ a : Fin (cap+1), ∀ i : Action order a.val F,
      Instrument (I a) (I a) (Ω a i) (K a i))
    (c : Context order cap F lim) (f : Visible order cap F lim Ω c → B) (rho : Density (I c.1)) :
    FiniteLaw B := ((chronology (M c.1) c.2.val).outcomeLaw rho).push f

theorem whole_handler_denotation {B : Type} [Fintype B] [DecidableEq B]
    (M : ∀ a : Fin (cap+1), ∀ i : Action order a.val F,
      Instrument (I a) (I a) (Ω a i) (K a i))
    (c : Context order cap F lim) (f : Visible order cap F lim Ω c → B) (rho : Density (I c.1)) :
    handlerReadout order cap F lim Ω M c f rho =
      ((chronology (M c.1) c.2.val).outcomeLaw rho).push f := rfl

/-- The handler's actual Born mass, summing every visible chronology and
the already-private Kraus alternatives inside the instrument probability. -/
theorem whole_handler_mass {B : Type} [Fintype B] [DecidableEq B]
    (M : ∀ a : Fin (cap+1), ∀ i : Action order a.val F,
      Instrument (I a) (I a) (Ω a i) (K a i))
    (c : Context order cap F lim) (f : Visible order cap F lim Ω c → B)
    (rho : Density (I c.1)) (b : B) :
    (handlerReadout order cap F lim Ω M c f rho).mass b =
      ∑ h : Visible order cap F lim Ω c, if f h=b then
        (chronology (M c.1) c.2.val).probability h rho else 0 := rfl

end WholeHandlers

#print axioms Context
#print axioms contextFintype
#print axioms contextDecidable
#print axioms context_ancilla_bound
#print axioms context_admissible
#print axioms makeContext
#print axioms context_coverage
#print axioms context_coverage_bounds
#print axioms tickWeight
#print axioms finishClock
#print axioms legal_finish
#print axioms endClock
#print axioms endClock_eq_tick_count
#print axioms idle
#print axioms contextInhabited
#print axioms idle_spec
#print axioms Visible
#print axioms Handler
#print axioms HandledContext
#print axioms handledContextFintype
#print axioms handledContextDecidable
#print axioms handler_coverage
#print axioms handlerReadout
#print axioms whole_handler_denotation
#print axioms whole_handler_mass

end SixBirdsBH.Closure.Contexts
