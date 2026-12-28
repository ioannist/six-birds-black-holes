import SixBirdsBH.Closure.TemporalSource

/-! Literal return of the OLD native program to the NEW temporal compiler.
The actual placed gate matrices (including T) and actual Pauli branches are
unchanged. Only their clock tags and explicit untouched Hole factor are added.
Visible histories are equivalent; private indices remain hidden and are
summed, not inserted into that equivalence. No source evolution, preparation,
island law or new instrument algebra is assumed or reproved here. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.TemporalNativeReturn

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Closure.TemporalProgram SixBirdsBH.Closure.TemporalSource
attribute [local instance] Classical.propDecidable

variable {P : Type} {n : ℕ} [Fintype P] [DecidableEq P]
  {order : P ≃ Fin n} {a : ℕ} {F : Fin (n+1) → Type} [∀ t, Fintype (F t)]

def liftWord (t : Fin (n+1)) (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a))) :
    List (Action order a F) := w.map (native t)

theorem liftWord_legal (t : Fin (n+1)) (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a))) :
    LegalFrom t.val (liftWord (F:=F) t w) := by
  induction w with
  | nil => trivial
  | cons i w ih => exact ⟨rfl,ih⟩

/-- Exact resource return, not merely membership under a larger invented
budget. Every old T count and actual measurement round is preserved. -/
theorem liftWord_resources (t : Fin (n+1))
    (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a))) :
    (liftWord (F:=F) t w).length=w.length ∧
    wordCost (nativeWordCost (fun _ _ => 1)) (liftWord (F:=F) t w)=w.length ∧
    wordCost (nativeWordCost (fun _ i => if i.isGate then 1 else 0)) (liftWord (F:=F) t w)=
      multiGateDepth w ∧
    wordCost (nativeWordCost (fun _ i => i.gateCount)) (liftWord (F:=F) t w)=multiGateCount w ∧
    wordCost (nativeWordCost (fun _ i => if i.isGate then 0 else 1)) (liftWord (F:=F) t w)=
      multiMeasurementRounds w ∧
    wordCost (nativeWordCost (fun _ i => i.tCount)) (liftWord (F:=F) t w)=multiTCount w ∧
    wordCost infallerCost (liftWord (F:=F) t w)=0 := by
  induction w with
  | nil => simp [liftWord,wordCost,multiGateDepth,multiGateCount,multiMeasurementRounds,multiTCount]
  | cons i w ih =>
    cases i <;> simp_all [liftWord,wordCost,nativeWordCost,infallerCost,native,
      multiGateDepth,multiGateCount,multiMeasurementRounds,multiTCount,
      MultiInstruction.isGate,MultiInstruction.gateCount,MultiInstruction.tCount,Nat.add_comm]

variable (Ω K : Sigma F → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

/-- Actual complete visible chronology, with only fixed native clock tags
forgotten. No source or private Kraus labels are part of this equivalence. -/
def historyEquiv (t : Fin (n+1)) :
    (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a))) →
      VisibleHistory Ω (liftWord (F:=F) t w) ≃ MultiHistory w
  | [] => Equiv.refl _
  | i::w => Equiv.prodCongr (Equiv.refl i.Outcome) (historyEquiv t w)

variable (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))

/-- Whole native operator identity for EVERY new private-history index.
This is a composition of actual gate/measurement operators, not an
identity-source or scalar-probability-only comparison. -/
theorem native_word_operator (S : LegalSchedule order) (t : Fin (n+1))
    (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a)))
    (h : VisibleHistory Ω (liftWord (F:=F) t w))
    (k : PrivateHistory K (liftWord (F:=F) t w)) :
    relocate (nativeChart order a t.val)
      ((TemporalSource.program Ω K support primitive S (liftWord t w)).op h k) =
      (1 : CMatrix (Basis (Hole order t.val)) _) ⊗ₖ
        (multiProgram w).op (historyEquiv Ω t w h) () := by
  induction w with
  | nil => simp [TemporalSource.program,chronology,liftWord,multiProgram,
      SixBirdsBH.Instruments.program,programWord,relocate_one,Matrix.one_kronecker_one]
  | cons i w ih =>
    change relocate (nativeChart order a t.val)
      ((TemporalSource.program Ω K support primitive S (liftWord t w)).op h.2 k.2 *
        (instruction Ω K support primitive S (native t i)).op h.1 k.1) = _
    rw [relocate_mul,ih]
    have hk : k.1=() := by cases k.1; rfl
    rw [hk]
    change ((1 : CMatrix (Basis (Hole order t.val)) _) ⊗ₖ
        (multiProgram w).op (historyEquiv Ω t w h.2) ()) *
      relocate (nativeChart order a t.val) ((nativeInstrument order a t.val i).op h.1 ()) = _
    rw [native_operator,← Matrix.mul_kronecker_mul,Matrix.one_mul]
    rfl

/-- All hidden summands are genuinely summed. Along a native-only lifted
word their product index has card one; infaller private branches are not
collapsed by this statement. Arbitrary input blocks retain Hole coherence. -/
theorem native_word_branch (S : LegalSchedule order) (t : Fin (n+1))
    (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a)))
    (h : VisibleHistory Ω (liftWord (F:=F) t w)) (X : CMatrix (Physical P a) _) :
    relocate (nativeChart order a t.val)
      ((TemporalSource.program Ω K support primitive S (liftWord t w)).branch h X) =
      ((multiProgram w).withReference (Basis (Hole order t.val))).branch
        (historyEquiv Ω t w h) (relocate (nativeChart order a t.val) X) := by
  have hcard : Fintype.card (PrivateHistory K (liftWord (F:=F) t w))=1 := by
    clear h X
    induction w with
    | nil => simp [PrivateHistory,Private,ProgramHistory,liftWord]
    | cons i w ih =>
      change Fintype.card (Unit × PrivateHistory K (liftWord (F:=F) t w))=1
      rw [Fintype.card_prod]
      change 1 * Fintype.card (PrivateHistory K (liftWord (F:=F) t w))=1
      simpa only [one_mul] using ih
  simp only [Instrument.branch,krausMap]
  rw [relocate_sum]
  simp_rw [relocate_mul,relocate_adjoint,native_word_operator Ω K support primitive S]
  simp only [Finset.sum_const,Finset.card_univ,hcard,one_smul,
    Instrument.withReference,Fintype.sum_unique]

def referenceChart (R : Type) (t : Fin (n+1)) :
    (R × Physical P a) ≃ ((R × Basis (Hole order t.val)) × Basis (Radiation order t.val ⊕ Fin a)) :=
  (Equiv.prodCongr (Equiv.refl R) (nativeChart order a t.val)).trans (Equiv.prodAssoc _ _ _).symm

/-- Every external reference/formation block is retained, together with the
actual untouched Hole factor. No product-input premise is present. -/
theorem native_word_reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (S : LegalSchedule order) (t : Fin (n+1))
    (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a)))
    (h : VisibleHistory Ω (liftWord (F:=F) t w)) (X : CMatrix (R × Physical P a) _) :
    relocate (referenceChart (order:=order) (a:=a) R t)
      (((TemporalSource.program Ω K support primitive S (liftWord t w)).withReference R).branch h X) =
      ((multiProgram w).withReference (R × Basis (Hole order t.val))).branch
        (historyEquiv Ω t w h) (relocate (referenceChart R t) X) := by
  ext ⟨⟨r,b⟩,i⟩ ⟨⟨s,c⟩,j⟩
  change (((TemporalSource.program Ω K support primitive S (liftWord t w)).withReference R).branch h X)
      (r,(nativeChart order a t.val).symm (b,i)) (s,(nativeChart order a t.val).symm (c,j)) = _
  rw [reference_branch_block,reference_branch_block]
  have hb := congrArg
    (fun Y : CMatrix (Basis (Hole order t.val) × Basis (Radiation order t.val ⊕ Fin a)) _ =>
      Y (b,i) (c,j))
    (native_word_branch Ω K support primitive S t w h (fun p q => X (r,p) (s,q)))
  dsimp only at hb
  rw [reference_branch_block] at hb
  exact hb

private theorem reference_probability {I O Ψ L R : Type}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype Ψ] [DecidableEq Ψ] [Fintype L] [Fintype R] [DecidableEq R]
    (M : Instrument I O Ψ L) (h : Ψ) (rho : Density (R × I)) :
    (M.withReference R).probability h rho =
      M.probability h ((rho.reindex (Equiv.prodComm _ _)).marginalRight) := by
  have hm : ((rho.reindex (Equiv.prodComm _ _)).marginalRight).matrix =
      ∑ r : R, (fun i j => rho.matrix (r,i) (r,j)) := by
    ext i j
    change (∑ r : R, rho.matrix (r,i) (r,j)) = _
    simp only [Finset.sum_apply]
  unfold Instrument.probability
  rw [hm]
  change (Matrix.trace ((M.withReference R).branch h rho.matrix)).re =
    (Matrix.trace (krausMap (M.op h) (∑ r : R, (fun i j => rho.matrix (r,i) (r,j))))).re
  rw [krausMap_sum,Matrix.trace_sum]
  congr 1
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
  simp_rw [reference_branch_block]
  rfl

def localInput (t : Fin (n+1)) (rho : Density (Physical P a)) :
    Density (Basis (Radiation order t.val ⊕ Fin a)) :=
  ((rho.reindex (nativeChart order a t.val)).reindex (Equiv.prodComm _ _)).marginalRight

/-- Actual old native probability on the true current radiation+ancilla
marginal. The full quantum identities above earn this scalar consequence. -/
theorem native_word_probability (S : LegalSchedule order) (t : Fin (n+1))
    (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a)))
    (h : VisibleHistory Ω (liftWord (F:=F) t w)) (rho : Density (Physical P a)) :
    (TemporalSource.program Ω K support primitive S (liftWord t w)).probability h rho =
      (multiProgram w).probability (historyEquiv Ω t w h) (localInput t rho) := by
  unfold Instrument.probability
  rw [← relocate_trace (nativeChart order a t.val),native_word_branch]
  change ((multiProgram w).withReference (Basis (Hole order t.val))).probability
    (historyEquiv Ω t w h) (rho.reindex (nativeChart order a t.val)) = _
  exact reference_probability _ _ _

/-- Every original free handler returns literally through the actual
visible-history equivalence, not merely a chosen successful decoder. -/
theorem native_word_handler {B : Type} [Fintype B] [DecidableEq B]
    (S : LegalSchedule order) (t : Fin (n+1))
    (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a)))
    (decode : MultiHistory w → B) (rho : Density (Physical P a)) :
    ((TemporalSource.program Ω K support primitive S (liftWord t w)).outcomeLaw rho).push
      (fun h => decode (historyEquiv Ω t w h)) = multiReadout w decode (localInput t rho) := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : VisibleHistory Ω (liftWord (F:=F) t w),
    if decode (historyEquiv Ω t w h)=b then
      (TemporalSource.program Ω K support primitive S (liftWord t w)).probability h rho else 0) =
    ∑ h : MultiHistory w, if decode h=b then (multiProgram w).probability h (localInput t rho) else 0
  exact Fintype.sum_equiv (historyEquiv Ω t w) _ _ (fun h => by rw [native_word_probability])

/-- Entire actual reference/Hole/local-output cq entry. Visible history is
kept in full and its old counterpart is exactly historyEquiv. -/
theorem native_word_reference_recorded_entry {R : Type} [Fintype R] [DecidableEq R]
    (S : LegalSchedule order) (t : Fin (n+1))
    (w : List (MultiInstruction (Radiation order t.val ⊕ Fin a)))
    (rho : Density (R × Physical P a))
    (h g : VisibleHistory Ω (liftWord (F:=F) t w))
    (r s : R) (b c : Basis (Hole order t.val)) (i j : Basis (Radiation order t.val ⊕ Fin a)) :
    (((TemporalSource.program Ω K support primitive S (liftWord t w)).withReference R).recorded.apply rho).matrix
      (h,(referenceChart R t).symm ((r,b),i)) (g,(referenceChart R t).symm ((s,c),j)) =
      if h=g then ((multiProgram w).withReference (R × Basis (Hole order t.val))).branch
        (historyEquiv Ω t w h) (relocate (referenceChart R t) rho.matrix) ((r,b),i) ((s,c),j)
      else 0 := by
  rw [Instrument.recorded_entry]
  change (if h=g then
    relocate (referenceChart R t)
      (((TemporalSource.program Ω K support primitive S (liftWord t w)).withReference R).branch h rho.matrix)
      ((r,b),i) ((s,c),j) else 0) = _
  rw [native_word_reference_branch]

#print axioms liftWord
#print axioms liftWord_legal
#print axioms liftWord_resources
#print axioms historyEquiv
#print axioms native_word_operator
#print axioms native_word_branch
#print axioms referenceChart
#print axioms native_word_reference_branch
#print axioms localInput
#print axioms native_word_probability
#print axioms native_word_handler
#print axioms native_word_reference_recorded_entry

end SixBirdsBH.Closure.TemporalNativeReturn
