import SixBirdsBH.Closure.Contexts
import SixBirdsBH.Closure.Translation.QuantumOutput
import SixBirdsBH.Recovery.ResponseObstruction

/-! An actual native decoder at cut t becomes an admitted time-zero context
by prefixing the literal original source ticks. Bounds inspect only syntax
and the actual old resource bill. The selected quantum output is retained
by its declared end interface; the classical-record all-ancilla trace in
CompiledContexts.family is not assigned that quantum-output meaning. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Translation.CodeContext

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Closure.TemporalProgram SixBirdsBH.Closure.TemporalSource
open SixBirdsBH.Closure.TemporalNativeReturn
attribute [local instance] Classical.propDecidable

variable {P D E : Type} {n cap depth : ℕ}
  [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E]
  {order : P ≃ Fin n} {F : Fin (n+1) → Type} [∀ t,Fintype (F t)]

/-- SAME actual decoder word, after the literal source tick prefix. -/
def decoderWord (t : Fin (n+1)) (c : QuantumCode (Radiation order t.val) D cap depth) :
    List (Action order c.1.1.val F) :=
  bareWord order c.1.1.val F t.val (by have := t.isLt; omega) ++
    liftWord t (NativeRelabel.relabelWord (NativeRelabel.oldWireEquiv _ c.1.1.val) c.1.2.1.val)

/-- Explicit sufficient resource bounds; no state, success, access or
desired output occurs in this independently evaluated admission test. -/
def Fits (lim : Limits) (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) : Prop :=
  t.val+c.1.2.1.val.length≤lim.length ∧
  c.1.2.1.val.length≤lim.nativeInstructions ∧
  multiGateDepth c.1.2.1.val≤lim.nativeGateLayers ∧
  multiGateCount c.1.2.1.val≤lim.nativeGates ∧
  multiMeasurementRounds c.1.2.1.val≤lim.nativeMeasurements ∧
  multiTCount c.1.2.1.val≤lim.nativeTGates

private theorem cost_append {A : Type} (cost : A → ℕ) (u v : List A) :
    wordCost cost (u++v)=wordCost cost u+wordCost cost v := by
  simp [wordCost,List.map_append,List.sum_append]

private theorem bare_cost {a : ℕ} (cost : Action order a F → ℕ) (d : ℕ)
    (hc : ∀ i : Fin n,cost (tick i)=d) (t : ℕ) (ht : t≤n) :
    wordCost cost (bareWord order a F t ht)=t*d := by
  induction t with
  | zero => simp [bareWord,wordCost]
  | succ t ih =>
    change wordCost cost (bareWord order a F t (by omega) ++ [tick ⟨t,by omega⟩])=(t+1)*d
    rw [cost_append,ih]
    simp only [wordCost,List.map_singleton,List.sum_singleton,hc,Nat.succ_mul]

theorem decoder_legal (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) : LegalFrom 0 (decoderWord (F:=F) t c) :=
  bareWord_legal_tail order c.1.1.val F t.val (by have := t.isLt; omega) _
    (liftWord_legal _ _)

/-- Exact original currency plus the earned source-tick clock. The prefix
adds only t to total chronology length; all decoder charges are unchanged. -/
theorem decoder_word_bill (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) :
    (decoderWord (F:=F) t c).length=t.val+c.1.2.1.val.length ∧
    wordCost (nativeWordCost (fun _ _ => 1)) (decoderWord (F:=F) t c)=c.1.2.1.val.length ∧
    wordCost (nativeWordCost (fun _ i => if i.isGate then 1 else 0))
      (decoderWord (F:=F) t c)=multiGateDepth c.1.2.1.val ∧
    wordCost (nativeWordCost (fun _ i => i.gateCount))
      (decoderWord (F:=F) t c)=multiGateCount c.1.2.1.val ∧
    wordCost (nativeWordCost (fun _ i => if i.isGate then 0 else 1))
      (decoderWord (F:=F) t c)=multiMeasurementRounds c.1.2.1.val ∧
    wordCost (nativeWordCost (fun _ i => i.tCount))
      (decoderWord (F:=F) t c)=multiTCount c.1.2.1.val ∧
    wordCost infallerCost (decoderWord (F:=F) t c)=0 ∧
    wordCost Contexts.tickWeight (decoderWord (F:=F) t c)=t.val := by
  have hb := QuantumOutput.code_bill_return (F:=F) t c
  have hz (cost : Action order c.1.1.val F → ℕ) (hc : ∀ i : Fin n,cost (tick i)=0) :
      wordCost cost (decoderWord (F:=F) t c) =
        wordCost cost (liftWord t (NativeRelabel.relabelWord
          (NativeRelabel.oldWireEquiv _ c.1.1.val) c.1.2.1.val)) := by
    rw [decoderWord,cost_append,bare_cost _ 0 hc]
    simp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [decoderWord,List.length_append,bareWord_length,hb.1]
  · exact (hz _ (fun _ => rfl)).trans hb.2.1
  · exact (hz _ (fun _ => rfl)).trans hb.2.2.1
  · exact (hz _ (fun _ => rfl)).trans hb.2.2.2.1
  · exact (hz _ (fun _ => rfl)).trans hb.2.2.2.2.1
  · exact (hz _ (fun _ => rfl)).trans hb.2.2.2.2.2.1
  · exact (hz _ (fun _ => rfl)).trans hb.2.2.2.2.2.2
  · have hp := bare_cost (order:=order) (F:=F) (a:=c.1.1.val)
      Contexts.tickWeight 1 (fun _ => rfl) t.val (by have := t.isLt; omega)
    have hv : wordCost Contexts.tickWeight
        (liftWord (F:=F) t (NativeRelabel.relabelWord
          (NativeRelabel.oldWireEquiv _ c.1.1.val) c.1.2.1.val))=0 := by
      simp [liftWord,wordCost,List.map_map,Function.comp_def,Contexts.tickWeight,native]
    exact (cost_append Contexts.tickWeight
      (bareWord order c.1.1.val F t.val (by have := t.isLt; omega))
      (liftWord (F:=F) t (NativeRelabel.relabelWord
        (NativeRelabel.oldWireEquiv _ c.1.1.val) c.1.2.1.val))).trans
      ((congrArg₂ (fun x y : ℕ => x+y) hp hv).trans
        (by simp only [Nat.mul_one,Nat.add_zero]))

theorem decoder_admissible (lim : Limits) (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) (hf : Fits lim t c) :
    Admissible lim 0 (decoderWord (F:=F) t c) := by
  have hb := decoder_word_bill (F:=F) t c
  refine ⟨decoder_legal t c,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hb.1] using hf.1
  · simpa only [hb.2.1] using hf.2.1
  · simpa only [hb.2.2.1] using hf.2.2.1
  · simpa only [hb.2.2.2.1] using hf.2.2.2.1
  · simpa only [hb.2.2.2.2.1] using hf.2.2.2.2.1
  · simpa only [hb.2.2.2.2.2.1] using hf.2.2.2.2.2
  · rw [hb.2.2.2.2.2.2.1]
    exact Nat.zero_le _

def context (lim : Limits) (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) (hf : Fits lim t c) :
    Contexts.Context order cap F lim :=
  Contexts.makeContext order cap F lim c.1.1.val (Nat.le_of_lt_succ c.1.1.isLt)
    (decoderWord t c) (decoder_admissible lim t c hf)

theorem context_spec (lim : Limits) (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) (hf : Fits lim t c) :
    (context (F:=F) lim t c hf).1.val=c.1.1.val ∧
    (context (F:=F) lim t c hf).2.val=decoderWord t c ∧
    Contexts.endClock order cap F lim (context lim t c hf)=t := by
  refine ⟨rfl,rfl,?_⟩
  apply Fin.ext
  rw [Contexts.endClock_eq_tick_count]
  exact (decoder_word_bill (F:=F) t c).2.2.2.2.2.2.2

variable (Ω K : Sigma F → Type) [∀ i,Fintype (Ω i)] [∀ i,DecidableEq (Ω i)]
  [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))

/-- The narrow fresh/source commutation identity needed here. It acts on
arbitrary complex blocks; no product-state or successful-code premise is
used. Only the accepted literal bare branch and actual preparation map enter. -/
theorem bare_preparation_branch {a : ℕ} (S : LegalSchedule order) (t : ℕ) (ht : t≤n)
    (h : VisibleHistory Ω (bareWord order a F t ht)) (X : CMatrix (Basis P) _) :
    (TemporalSource.program Ω K support primitive S (bareWord order a F t ht)).branch h
      (krausMap (prepare (P:=P) a).op X) =
      krausMap (prepare (P:=P) a).op (S.cumulative t*X*(S.cumulative t)ᴴ) := by
  rw [TemporalSource.bare_branch]
  simp only [prepare,appendBasisFamily_map]
  change relocate (sumBasisEquiv P (Fin a)).symm
      (S.cumulative t ⊗ₖ (1 : CMatrix (Basis (Fin a)) _)) *
    relocate (sumBasisEquiv P (Fin a)).symm
      (X ⊗ₖ (basisState (zeroWord (Fin a))).matrix) *
      (relocate (sumBasisEquiv P (Fin a)).symm
        (S.cumulative t ⊗ₖ (1 : CMatrix (Basis (Fin a)) _)))ᴴ =
    relocate (sumBasisEquiv P (Fin a)).symm
      ((S.cumulative t*X*(S.cumulative t)ᴴ) ⊗ₖ (basisState (zeroWord (Fin a))).matrix)
  rw [← relocate_adjoint,← relocate_mul,← relocate_mul]
  congr 1
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

private theorem quantum_matrix {I O R T L : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    [Fintype T] [DecidableEq T] [Fintype L]
    (M : Instrument I O T L) (rho : Density (R × I)) :
    ((M.forget.withReference R).apply rho).matrix =
      ∑ h : T,(M.withReference R).branch h rho.matrix :=
  (Instrument.branch_sum (M.withReference R) rho.matrix).symm

private theorem bare_card {a : ℕ} (t : ℕ) (ht : t≤n) :
    Fintype.card (VisibleHistory Ω (bareWord order a F t ht))=1 := by
  induction t with
  | zero => simp [bareWord,VisibleHistory,History,ProgramHistory]
  | succ t ih =>
    change Fintype.card (VisibleHistory Ω
      (bareWord order a F t (by omega) ++ [tick ⟨t,by omega⟩]))=1
    rw [← Fintype.card_congr (historyAppend (Ω:=Outcome Ω)
      (bareWord order a F t (by omega)) [tick ⟨t,by omega⟩]),Fintype.card_prod]
    simp [ih,VisibleHistory,History,ProgramHistory,Outcome,tick]

/-- Actual zero preparation may move past this actual source tick prefix,
with the entire arbitrary original Ref/E_F retained. This identifies the
source, rather than installing a preparation/source equality as a field. -/
theorem bare_preparation_source {a : ℕ} (S : LegalSchedule order)
    (rho : Density (Basis P × Basis E)) (t : ℕ) (ht : t≤n) :
    (((TemporalSource.program Ω K support primitive S (bareWord order a F t ht)).forget.withReference
      (Basis E)).apply (((prepare (P:=P) a).withReference (Basis E)).apply
        (rho.reindex (Equiv.prodComm _ _)))) =
      ((prepare (P:=P) a).withReference (Basis E)).apply
        ((S.state rho t).reindex (Equiv.prodComm _ _)) := by
  apply density_ext
  rw [quantum_matrix]
  have hb (h : VisibleHistory Ω (bareWord order a F t ht)) :
      ((TemporalSource.program Ω K support primitive S (bareWord order a F t ht)).withReference
        (Basis E)).branch h
          ((((prepare (P:=P) a).withReference (Basis E)).apply
            (rho.reindex (Equiv.prodComm _ _))).matrix) =
      (((prepare (P:=P) a).withReference (Basis E)).apply
        ((S.state rho t).reindex (Equiv.prodComm _ _))).matrix := by
    ext ⟨e,p⟩ ⟨f,q⟩
    rw [reference_branch_block]
    change ((TemporalSource.program Ω K support primitive S (bareWord order a F t ht)).branch h
      (referenceBlock (((prepare (P:=P) a).withReference (Basis E)).apply
        (rho.reindex (Equiv.prodComm _ _))) e f)) p q = _
    rw [← (prepare (P:=P) a).referenceBlock_apply,bare_preparation_branch]
    have hs : referenceBlock ((S.state rho t).reindex (Equiv.prodComm _ _)) e f =
        S.cumulative t * referenceBlock (rho.reindex (Equiv.prodComm _ _)) e f * (S.cumulative t)ᴴ := by
      ext x y
      simp [referenceBlock,LegalSchedule.state,Density.encode,Density.reindex,
        Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
        Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite]
    change _ = referenceBlock (((prepare (P:=P) a).withReference (Basis E)).apply
      ((S.state rho t).reindex (Equiv.prodComm _ _))) e f p q
    rw [← (prepare (P:=P) a).referenceBlock_apply,hs]
  simp_rw [hb]
  simp only [Finset.sum_const,Finset.card_univ,bare_card Ω t ht,one_smul]

private theorem program_append_quantum {a : ℕ} (S : LegalSchedule order)
    (u v : List (Action order a F)) (rho : Density (Basis E × Physical P a)) :
    (((TemporalSource.program Ω K support primitive S (u++v)).forget.withReference (Basis E)).apply rho) =
      (((TemporalSource.program Ω K support primitive S v).forget.withReference (Basis E)).apply
        (((TemporalSource.program Ω K support primitive S u).forget.withReference (Basis E)).apply rho)) := by
  have hc (h : VisibleHistory Ω u) (g : VisibleHistory Ω v) :
      ((TemporalSource.program Ω K support primitive S (u++v)).withReference (Basis E)).branch
        (historyAppend u v (h,g)) rho.matrix =
      ((TemporalSource.program Ω K support primitive S v).withReference (Basis E)).branch g
        (((TemporalSource.program Ω K support primitive S u).withReference (Basis E)).branch h rho.matrix) := by
    simp only [TemporalSource.program_reference_branch,branchFold_append]
  apply density_ext
  rw [quantum_matrix,quantum_matrix,quantum_matrix]
  rw [← (historyAppend (Ω:=Outcome Ω) u v).sum_comp]
  simp only [Fintype.sum_prod_type,hc]
  simp_rw [Instrument.branch,krausMap_sum]
  exact Finset.sum_comm

/-- The selected-output interpretation of the ACTUAL admitted context.
The choice of output is the SAME old code's end selector and wire chart,
not the classical all-ancilla trace of CompiledContexts.family. -/
def completedOutput (lim : Limits) (S : LegalSchedule order) (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) (hf : Fits lim t c)
    (rho : Density (Basis P × Basis E)) :
    Density ((Basis E × Basis (Hole order t.val)) × Basis D) :=
  let j := context (F:=F) lim t c hf
  let execution := (Instrument.ofChannel (prepare (P:=P) j.1.val)).comp
    (TemporalSource.program Ω K support primitive S j.2.val)
  let final := execution.comp (Instrument.ofChannel (QuantumOutput.endSelector t c.1.2.2.1))
  let state := (final.forget.withReference (Basis E)).apply (rho.reindex (Equiv.prodComm _ _))
  (state.reindex (Equiv.prodAssoc _ _ _).symm).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv c.2))

set_option maxHeartbeats 800000 in
/-- An actual time-zero admitted decoder returns the full selected-output
Ref/Hole state of the SAME native code at the SAME original evolved source
cut. Admission and freshness/source matching have both been earned above. -/
theorem completed_output_return (lim : Limits) (S : LegalSchedule order) (t : Fin (n+1))
    (c : QuantumCode (Radiation order t.val) D cap depth) (hf : Fits lim t c)
    (rho : Density (Basis P × Basis E)) :
    completedOutput Ω K support primitive lim S t c hf rho =
      QuantumOutput.codeAtCut Ω K support primitive S t c
        ((S.state rho t.val).reindex (Equiv.prodComm _ _)) := by
  let a := c.1.1.val
  let u := bareWord order a F t.val (by have := t.isLt; omega)
  let v := liftWord (F:=F) t (NativeRelabel.relabelWord
    (NativeRelabel.oldWireEquiv _ a) c.1.2.1.val)
  let prepared := ((prepare (P:=P) a).withReference (Basis E)).apply
    (rho.reindex (Equiv.prodComm _ _))
  have hp := bare_preparation_source (a:=a) Ω K support primitive S rho t.val
    (by have := t.isLt; omega)
  have hr := (program_append_quantum Ω K support primitive S u v prepared).trans
    (congrArg (fun sigma =>
      (((TemporalSource.program Ω K support primitive S v).forget.withReference (Basis E)).apply sigma)) hp)
  let finish (sigma : Density (Basis E × Physical P a)) :
      Density ((Basis E × Basis (Hole order t.val)) × Basis D) :=
    ((((QuantumOutput.endSelector t c.1.2.2.1).withReference (Basis E)).apply sigma).reindex
      (Equiv.prodAssoc _ _ _).symm).reindex
        (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv c.2))
  have hfini := congrArg finish hr
  simpa only [finish,u,v,prepared,a,completedOutput,context,Contexts.makeContext,
    QuantumOutput.codeAtCut,QuantumOutput.atCut,decoderWord,
    Instrument.quantum_comp_reference,Instrument.ofChannel_quantum_reference] using hfini

#print axioms decoderWord
#print axioms Fits
#print axioms decoder_legal
#print axioms decoder_word_bill
#print axioms decoder_admissible
#print axioms context
#print axioms context_spec
#print axioms bare_preparation_branch
#print axioms bare_preparation_source
#print axioms completedOutput
#print axioms completed_output_return

end SixBirdsBH.Closure.Translation.CodeContext

