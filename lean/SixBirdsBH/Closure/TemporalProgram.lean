import SixBirdsBH.Decoding.AncillasOutputs
import SixBirdsBH.Evaporation.ScheduleDynamics

/-! Independently fixed finite temporal syntax and its general-Kraus
chronological compiler. Native operations are typed on the radiation actually
available at their clock plus a fixed fresh ancillary pool. Infaller symbols
are a finite declared alphabet. Syntactic admission does not inspect S, a
source state, target, fidelity, or a recognition premise. The source embedding
is constructed in TemporalSource. The older Unit-private native program is
reused as an instruction primitive, not reproved here. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.TemporalProgram

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding
attribute [local instance] Classical.propDecidable

variable {P : Type} {n : ℕ} [Fintype P] [DecidableEq P]

abbrev Action (order : P ≃ Fin n) (a : ℕ) (F : Fin (n+1) → Type) :=
  Fin n ⊕ ((Σ t : Fin (n+1), MultiInstruction (Radiation order t.val ⊕ Fin a)) ⊕ Sigma F)

def tick {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type} (t : Fin n) :
    Action order a F := .inl t

def native {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type}
    (t : Fin (n+1)) (i : MultiInstruction (Radiation order t.val ⊕ Fin a)) :
    Action order a F := .inr (.inl ⟨t,i⟩)

def infall {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type}
    (t : Fin (n+1)) (i : F t) : Action order a F := .inr (.inr ⟨t,i⟩)

def actionClock {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type} :
    Action order a F → ℕ
  | .inl t => t.val
  | .inr (.inl ⟨t,_⟩) => t.val
  | .inr (.inr ⟨t,_⟩) => t.val

def actionAfter {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type} :
    Action order a F → ℕ
  | .inl t => t.val+1
  | i => actionClock i

def LegalFrom {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type} :
    ℕ → List (Action order a F) → Prop
  | _,[] => True
  | c,i::w => actionClock i=c ∧ LegalFrom (actionAfter i) w

/-- Bounds are fixed before any source, success test or target is named.
Infaller primitives have their own count, not an invented native gate bill. -/
structure Limits where
  length : ℕ
  nativeInstructions : ℕ
  nativeGateLayers : ℕ
  nativeGates : ℕ
  nativeMeasurements : ℕ
  nativeTGates : ℕ
  infallerPrimitives : ℕ

def nativeWordCost {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type}
    (cost : ∀ t : Fin (n+1), MultiInstruction (Radiation order t.val ⊕ Fin a) → ℕ) :
    Action order a F → ℕ
  | .inr (.inl ⟨t,i⟩) => cost t i
  | _ => 0

def infallerCost {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type} :
    Action order a F → ℕ
  | .inr (.inr _) => 1
  | _ => 0

def wordCost {A : Type} (cost : A → ℕ) (w : List A) : ℕ := (w.map cost).sum

def Admissible {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type}
    (lim : Limits) (start : ℕ) (w : List (Action order a F)) : Prop :=
  LegalFrom start w ∧ w.length ≤ lim.length ∧
  wordCost (nativeWordCost (fun _ _ => 1)) w ≤ lim.nativeInstructions ∧
  wordCost (nativeWordCost (fun _ i => if i.isGate then 1 else 0)) w ≤ lim.nativeGateLayers ∧
  wordCost (nativeWordCost (fun _ i => i.gateCount)) w ≤ lim.nativeGates ∧
  wordCost (nativeWordCost (fun _ i => if i.isGate then 0 else 1)) w ≤ lim.nativeMeasurements ∧
  wordCost (nativeWordCost (fun _ i => i.tCount)) w ≤ lim.nativeTGates ∧
  wordCost infallerCost w ≤ lim.infallerPrimitives

theorem admissible_nil {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type}
    (lim : Limits) (start : ℕ) : Admissible (order:=order) (a:=a) (F:=F) lim start [] := by
  simp [Admissible,LegalFrom,wordCost]

variable {A : Type} [Fintype A] [DecidableEq A]

def exactWords : ℕ → Finset (List A)
  | 0 => {[]}
  | d+1 => Finset.univ.biUnion (fun i => (exactWords d).image (i::·))

theorem mem_exactWords (w : List A) (d : ℕ) : w ∈ exactWords d ↔ w.length=d := by
  induction d generalizing w with
  | zero => simp [exactWords]
  | succ d ih => cases w with
    | nil => simp [exactWords]
    | cons i w => simp [exactWords,ih]

def boundedWords (d : ℕ) : Finset (List A) :=
  (Finset.range (d+1)).biUnion exactWords

theorem mem_boundedWords (w : List A) (d : ℕ) : w ∈ boundedWords d ↔ w.length≤d := by
  simp only [boundedWords,Finset.mem_biUnion,Finset.mem_range,mem_exactWords]
  constructor
  · rintro ⟨k,hk,rfl⟩; omega
  · intro h; exact ⟨w.length,by omega,rfl⟩

def admittedWords (order : P ≃ Fin n) (a : ℕ) (F : Fin (n+1) → Type)
    [∀ t, Fintype (F t)] (lim : Limits) (start : ℕ) : Finset (List (Action order a F)) :=
  (boundedWords lim.length).filter (Admissible lim start)

theorem mem_admittedWords (order : P ≃ Fin n) (a : ℕ) (F : Fin (n+1) → Type)
    [∀ t, Fintype (F t)] (lim : Limits) (start : ℕ) (w : List (Action order a F)) :
    w ∈ admittedWords order a F lim start ↔ Admissible lim start w := by
  simp only [admittedWords,Finset.mem_filter,mem_boundedWords]
  exact ⟨And.right,fun h => ⟨h.2.1,h⟩⟩

theorem nil_mem_admittedWords (order : P ≃ Fin n) (a : ℕ) (F : Fin (n+1) → Type)
    [∀ t, Fintype (F t)] (lim : Limits) (start : ℕ) :
    [] ∈ admittedWords order a F lim start :=
  (mem_admittedWords order a F lim start []).mpr (admissible_nil lim start)

/-- Literal chronological ticks, independent of the schedule's actual gates. -/
def bareWord (order : P ≃ Fin n) (a : ℕ) (F : Fin (n+1) → Type) :
    (t : ℕ) → t≤n → List (Action order a F)
  | 0,_ => []
  | t+1,ht => bareWord order a F t (by omega) ++ [tick ⟨t,by omega⟩]

theorem bareWord_length (order : P ≃ Fin n) (a : ℕ) (F : Fin (n+1) → Type)
    (t : ℕ) (ht : t≤n) : (bareWord order a F t ht).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [bareWord,ih]

theorem bareWord_legal_tail (order : P ≃ Fin n) (a : ℕ) (F : Fin (n+1) → Type)
    (t : ℕ) (ht : t≤n) (v : List (Action order a F)) (hv : LegalFrom t v) :
    LegalFrom 0 (bareWord order a F t ht ++ v) := by
  induction t generalizing v with
  | zero => simpa [bareWord] using hv
  | succ t ih =>
    simp only [bareWord,List.append_assoc,List.singleton_append]
    apply ih (by omega)
    exact ⟨rfl,hv⟩

section GeneralKraus
variable {I : Type} [Fintype I] [DecidableEq I]
  {Ω K : A → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

/-- General private histories are a DIFFERENT dependent product from the
visible complete chronology; only the latter is recorded. -/
abbrev History (w : List A) := ProgramHistory Ω w
abbrev Private (w : List A) := ProgramHistory K w

/-- Composition constructs completeness recursively from actual primitives.
No chronological outcome or private Kraus summand is pruned by support. -/
def chronology (M : ∀ i : A, Instrument I I (Ω i) (K i)) :
    (w : List A) → Instrument I I (History (Ω:=Ω) w) (Private (K:=K) w)
  | [] =>
    { op := fun _ _ => 1
      complete := by simp [History,Private,ProgramHistory] }
  | i::w => (M i).comp (chronology M w)

def branchFold (M : ∀ i : A, Instrument I I (Ω i) (K i)) :
    (w : List A) → History (Ω:=Ω) w → CMatrix I I → CMatrix I I
  | [],_,X => X
  | i::w,h,X => branchFold M w h.2 ((M i).branch h.1 X)

theorem chronology_branch (M : ∀ i : A, Instrument I I (Ω i) (K i))
    (w : List A) (h : History (Ω:=Ω) w) (X : CMatrix I I) :
    (chronology M w).branch h X = branchFold M w h X := by
  induction w generalizing X with
  | nil => simp [chronology,branchFold,Instrument.branch,krausMap,Private,ProgramHistory]
  | cons i w ih =>
    change ((M i).comp (chronology M w)).branch (h.1,h.2) X = _
    rw [Instrument.comp_branch,ih]
    rfl

theorem chronology_op_append (M : ∀ i : A, Instrument I I (Ω i) (K i))
    (u v : List A) (h : History (Ω:=Ω) u) (g : History (Ω:=Ω) v)
    (k : Private (K:=K) u) (l : Private (K:=K) v) :
    (chronology M (u++v)).op (historyAppend u v (h,g)) (historyAppend u v (k,l)) =
      (chronology M v).op g l * (chronology M u).op h k := by
  induction u with
  | nil => simp [chronology,historyAppend]
  | cons i u ih =>
    change (chronology M (u++v)).op (historyAppend u v (h.2,g))
      (historyAppend u v (k.2,l)) * (M i).op h.1 k.1 = _
    rw [ih]
    exact Matrix.mul_assoc _ _ _

theorem branchFold_append (M : ∀ i : A, Instrument I I (Ω i) (K i))
    (u v : List A) (h : History (Ω:=Ω) u) (g : History (Ω:=Ω) v) (X : CMatrix I I) :
    branchFold M (u++v) (historyAppend u v (h,g)) X =
      branchFold M v g (branchFold M u h X) := by
  induction u generalizing X with
  | nil => rfl
  | cons i u ih => exact ih h.2 ((M i).branch h.1 X)

theorem chronology_append_branch (M : ∀ i : A, Instrument I I (Ω i) (K i))
    (u v : List A) (h : History (Ω:=Ω) u) (g : History (Ω:=Ω) v) (X : CMatrix I I) :
    (chronology M (u++v)).branch (historyAppend u v (h,g)) X =
      (chronology M v).branch g ((chronology M u).branch h X) := by
  simp only [chronology_branch,branchFold_append]

theorem chronology_prefix_probability (M : ∀ i : A, Instrument I I (Ω i) (K i))
    (u v : List A) (h : History (Ω:=Ω) u) (rho : Density I) :
    (∑ g : History (Ω:=Ω) v,
      (chronology M (u++v)).probability (historyAppend u v (h,g)) rho) =
      (chronology M u).probability h rho := by
  calc
    _ = ∑ g : History (Ω:=Ω) v,
        ((chronology M u).comp (chronology M v)).probability (h,g) rho := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Instrument.probability,Instrument.probability,chronology_append_branch,
        Instrument.comp_branch]
    _ = _ := Instrument.comp_probability_first _ _ _ _

theorem chronology_recorded_entry (M : ∀ i : A, Instrument I I (Ω i) (K i))
    (w : List A) (rho : Density I) (h g : History (Ω:=Ω) w) (x y : I) :
    ((chronology M w).recorded.apply rho).matrix (h,x) (g,y) =
      if h=g then branchFold M w h rho.matrix x y else 0 := by
  rw [Instrument.recorded_entry,chronology_branch]

variable {R : Type} [Fintype R] [DecidableEq R]

theorem reference_comp_branch {J O Ψ L : Type} [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype Ψ] [DecidableEq Ψ] [Fintype L]
    {Ξ H : Type} [Fintype Ξ] [DecidableEq Ξ] [Fintype H]
    (M : Instrument I J Ψ L) (N : Instrument J O Ξ H)
    (h : Ψ) (g : Ξ) (X : CMatrix (R × I) (R × I)) :
    ((M.comp N).withReference R).branch (h,g) X =
      (N.withReference R).branch g ((M.withReference R).branch h X) := by
  have hop : ((M.comp N).withReference R).op (h,g) =
      ((M.withReference R).comp (N.withReference R)).op (h,g) := by
    funext p
    rcases p with ⟨l,k⟩
    change (1 : CMatrix R R) ⊗ₖ (N.op g k*M.op h l) =
      ((1 : CMatrix R R) ⊗ₖ N.op g k)*((1 : CMatrix R R) ⊗ₖ M.op h l)
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  change krausMap (((M.comp N).withReference R).op (h,g)) X = _
  rw [hop]
  exact Instrument.comp_branch _ _ _ _ _

theorem chronology_reference_branch (M : ∀ i : A, Instrument I I (Ω i) (K i))
    (w : List A) (h : History (Ω:=Ω) w) (X : CMatrix (R × I) (R × I)) :
    ((chronology M w).withReference R).branch h X =
      branchFold (fun i => (M i).withReference R) w h X := by
  induction w generalizing X with
  | nil => simp [chronology,branchFold,Instrument.withReference,Instrument.branch,krausMap,
      Private,ProgramHistory,Matrix.one_kronecker_one]
  | cons i w ih =>
    change (((M i).comp (chronology M w)).withReference R).branch (h.1,h.2) X = _
    rw [reference_comp_branch,ih]
    rfl

theorem chronology_reference_recorded_entry (M : ∀ i : A, Instrument I I (Ω i) (K i))
    (w : List A) (rho : Density (R × I)) (h g : History (Ω:=Ω) w)
    (r s : R) (x y : I) :
    (((chronology M w).withReference R).recorded.apply rho).matrix
      (h,(r,x)) (g,(s,y)) =
      if h=g then branchFold (fun i => (M i).withReference R) w h rho.matrix (r,x) (s,y) else 0 := by
  rw [Instrument.recorded_entry,chronology_reference_branch]

end GeneralKraus

#print axioms Action
#print axioms tick
#print axioms native
#print axioms infall
#print axioms actionClock
#print axioms actionAfter
#print axioms LegalFrom
#print axioms Limits
#print axioms nativeWordCost
#print axioms infallerCost
#print axioms wordCost
#print axioms Admissible
#print axioms admissible_nil
#print axioms exactWords
#print axioms mem_exactWords
#print axioms boundedWords
#print axioms mem_boundedWords
#print axioms admittedWords
#print axioms mem_admittedWords
#print axioms nil_mem_admittedWords
#print axioms bareWord
#print axioms bareWord_length
#print axioms bareWord_legal_tail
#print axioms History
#print axioms Private
#print axioms chronology
#print axioms branchFold
#print axioms chronology_branch
#print axioms chronology_op_append
#print axioms branchFold_append
#print axioms chronology_append_branch
#print axioms chronology_prefix_probability
#print axioms chronology_recorded_entry
#print axioms reference_comp_branch
#print axioms chronology_reference_branch
#print axioms chronology_reference_recorded_entry

end SixBirdsBH.Closure.TemporalProgram
